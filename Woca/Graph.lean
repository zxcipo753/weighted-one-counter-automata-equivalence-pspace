module
public import Woca.Scale

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E : Type*} [Fintype Q] [Fintype E] [DecidableEq A] [DecidableEq Q]
variable (B : Machine (Option A) Q E ℚ)
variable {N R i h : ℕ} (w : List A)

omit [Fintype Q] [Fintype E] [DecidableEq Q] [DecidableEq A] in
theorem reads (i : ℕ) (e : E) :
    B.consume (w.drop i) e ↔ B.letter e = none ∨ B.letter e = w[i]? := by
  unfold consume
  cases B.letter e with
  | none => simp
  | some a =>
    change (w.drop i).take 1 = [a] ↔ _
    rw [List.take_one,List.head?_drop]
    cases w[i]? <;> simp [eq_comm]

omit [Fintype Q] [Fintype E] [DecidableEq Q] [DecidableEq A] in
theorem advance (hi : i ≤ w.length) (e : E) (g : B.consume (w.drop i) e) :
    i + (B.letter e).toList.length ≤ w.length := by
  unfold consume at g
  have k := congrArg List.length g
  rw [List.length_take,List.length_drop] at k
  omega

theorem entry_node (hi : i ≤ w.length) (hh : h ≤ R) (q : Q) (t : ℕ) :
    B.entry (fun j => w[j]?) (t+1) (point w.length R i q h) =
    (B.denom : ℚ) * (B.stopValue (w.drop i) q h * B.denom^t +
      ∑ e, if B.fires q h e ∧ B.consume (w.drop i) e then B.weight e *
        B.entry (fun j => w[j]?) t (point w.length R (i+(B.letter e).toList.length)
          (B.dst e) ((B.move e).next h)) else 0) := by
  have done : w.drop i = [] ↔ i = w.length := by
    rw [← List.length_eq_zero_iff,List.length_drop]; omega
  rw [entry_step]
  congr 1
  simp only [Slot,Fintype.sum_sum_type]
  have v : point w.length R i q h =
      some (some (⟨i,by omega⟩,q,⟨h,by omega⟩)) := by
    simp [point,min_eq_left hi,min_eq_left hh]
  rw [v]
  simp only [arc,sum_const_zero,zero_add]
  congr 1
  · rw [sum_eq_single_of_mem (q,decide (0<h)) (mem_univ _)]
    · simp only [stopValue,done,original]
      split_ifs <;> simp_all [entry_sink]
    rintro ⟨r,b⟩ _ ne
    simp [ne]
  apply sum_congr rfl
  intro e _
  have := B.reads w i e
  split_ifs <;> simp [original] <;> tauto

theorem entry_run (hi : i ≤ w.length) (q : Q) (t : ℕ) (hh : h+t ≤ R) :
    B.entry (fun j => w[j]?) (t+1) (point w.length R i q h) =
      (B.denom : ℚ)^(t+1) * B.bounded t (w.drop i) q h := by
  induction t generalizing h i q with
  | zero =>
    rw [B.entry_node w hi (by omega),bounded]
    simp [entry,point]
  | succ t ih =>
    rw [B.entry_node w hi (by omega),bounded,pow_succ' _ (t+1),mul_assoc]
    congr 1
    rw [mul_add,mul_sum]
    congr 1
    · simp [mul_comm]
    apply sum_congr rfl
    intro e _
    split
    · rename_i a
      have := (B.move e).bounds h
      rw [ih (B.advance w hi e a.2) _ (by omega),List.drop_drop,mul_left_comm]
    simp

theorem graph_exact (good : B.FiniteSuccess) {m : ℕ} (size : Fintype.card Q ≤ m)
    (len : w.length ≤ N) (time : fuel m N ≤ R) :
    (((B.graph w.length R (fun i => w[i]?))^(R+2)) none (some none) : ℚ) =
      (B.denom : ℚ)^(R+2) * B.silentValue w := by
  change B.entry _ _ (N := w.length) (R := R) none = _
  rw [entry_source,← B.bounded_correct good w len size time,boundedValue,pow_succ' _ (R+1),
    mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [B.entry_run w (Nat.zero_le _) _ R (by omega),List.drop_zero,mul_left_comm]

def testEntry (N R : ℕ) (read : ℕ → Option A) (m : ℕ) :=
  Modular.residue (B.graph N R read) m (Nat.log 2 (R+2)+1) (R+2) none (some none)

theorem modular_correct (good : B.FiniteSuccess) {m : ℕ} (size : Fintype.card Q ≤ m)
    (len : w.length ≤ N) (time : fuel m N ≤ R) {a : ℕ} (ha : 0 < a)
    (bound : B.rowSize < 2^a) :
    B.silentValue w = 0 ↔ ∀ d, 2 ≤ d → d ≤ 2*(a*(R+2)) →
      B.testEntry w.length R (fun i => w[i]?) d = 0 := by
  unfold testEntry
  rw [← Modular.matrix_zero _ _ _ ha (by omega) (fun i => (B.row_size _ i).trans_lt bound)]
  have pos : (B.denom : ℚ) ≠ 0 := by exact_mod_cast B.denom_pos.ne'
  rw [← Int.cast_eq_zero (α := ℚ),B.graph_exact w good size len time,mul_eq_zero]
  simp [pos]

end Woca.Machine
