module
public import Woca.Evaluate
public import Woca.Modular

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E : Type*} (B : Machine (Option A) Q E ℚ)
abbrev Slot (Q E : Type*) := Unit ⊕ Q ⊕ (Q × Bool) ⊕ E

def original : Slot Q E → ℚ
  | .inl _ => 1
  | .inr (.inl q) => B.init q
  | .inr (.inr (.inl (q,b))) => B.final q b
  | .inr (.inr (.inr e)) => B.weight e

variable [Fintype Q] [Fintype E]
def denom := ∏ s, (B.original s).den
def scaled (s : Slot Q E) : ℤ :=
  (B.denom / (B.original s).den : ℕ) * (B.original s).num

theorem denom_pos : 0 < B.denom :=
  prod_pos fun _ _ => Rat.den_pos _

theorem cast_scaled (s : Slot Q E) : (B.scaled s : ℚ) = B.denom * B.original s := by
  have d : (B.original s).den ∣ B.denom :=
    dvd_prod_of_mem (fun t => (B.original t).den) (mem_univ s)
  simp only [scaled,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]
  rw [mul_left_comm,← Nat.cast_mul,Nat.div_mul_cancel d,mul_comm]

abbrev Vertex (Q : Type*) (N R : ℕ) := Option (Option (Fin (N+1) × Q × Fin (R+1)))
def point (N R i : ℕ) (q : Q) (h : ℕ) : Vertex Q N R :=
  some (some (⟨min i N,Nat.lt_succ_of_le (Nat.min_le_right i N)⟩,q,
    ⟨min h R,Nat.lt_succ_of_le (Nat.min_le_right h R)⟩))

variable [DecidableEq A] [DecidableEq Q] {N R : ℕ}

/-- At the boundary the destination is clamped. In the part of the graph
reachable within the step budget, a legal move never uses the clamp. -/
def arc (read : ℕ → Option A) : Vertex Q N R → Slot Q E → Option (Vertex Q N R)
  | none, .inr (.inl q) => some (point N R 0 q 0)
  | some none, .inl _ => some (some none)
  | some (some (i,q,h)), .inr (.inr (.inl (r,b))) =>
    if (r,b) = (q,decide (0<h.val)) ∧ i.val = N then some (some none) else none
  | some (some (i,q,h)), .inr (.inr (.inr e)) =>
    if B.fires q h.val e ∧ (B.letter e = none ∨ B.letter e = read i.val) then
      some (point N R (i.val+(B.letter e).toList.length) (B.dst e) ((B.move e).next h.val))
    else none
  | _, _ => none

def graph (N R : ℕ) (read : ℕ → Option A) : Matrix (Vertex Q N R) (Vertex Q N R) ℤ :=
  Matrix.of fun i j => ∑ s, if B.arc read i s = some j then B.scaled s else 0

def rowSize := ∑ s, (B.scaled s).natAbs

theorem row_size (read : ℕ → Option A) (i : Vertex Q N R) :
    ∑ j, (B.graph N R read i j).natAbs ≤ B.rowSize := by
  unfold graph rowSize
  simp only [Matrix.of_apply]
  apply (sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  cases B.arc read i s with
  | none => simp
  | some j => rw [sum_eq_single_of_mem j (mem_univ _)]
              · simp
              intro k _ hk; simp [Ne.symm hk]

def entry (read : ℕ → Option A) (t : ℕ) (i : Vertex Q N R) : ℚ :=
  ((B.graph N R read ^ t) i (some none) : ℤ)

theorem entry_step (read : ℕ → Option A) (t : ℕ) (i : Vertex Q N R) :
    B.entry read (t+1) i = (B.denom : ℚ) * ∑ s,
      match B.arc read i s with
      | none => 0
      | some j => B.original s * B.entry read t j := by
  unfold entry
  rw [pow_succ',Matrix.mul_apply]
  simp only [graph,Matrix.of_apply,sum_mul,Int.cast_sum,Int.cast_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro s _
  cases B.arc read i s with
  | none => simp
  | some j => simp [ite_mul,eq_comm,B.cast_scaled,mul_assoc]

theorem entry_sink (read : ℕ → Option A) (t : ℕ) :
    B.entry (N := N) (R := R) read t (some none) = (B.denom : ℚ)^t := by
  induction t with
  | zero => simp [entry]
  | succ t ih =>
    rw [entry_step]
    simp [Slot,Fintype.sum_sum_type,arc,original,ih,pow_succ']

theorem entry_source (read : ℕ → Option A) (t : ℕ) :
    B.entry (N := N) (R := R) read (t+1) none = (B.denom : ℚ) *
      ∑ q, B.init q * B.entry read t (point N R 0 q 0) := by
  rw [entry_step]
  simp [Slot,Fintype.sum_sum_type,arc,original]

end Woca.Machine
