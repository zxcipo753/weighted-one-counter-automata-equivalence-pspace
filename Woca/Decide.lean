module
public import Woca.Link

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E F R D : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A]
    [LinearOrder A] [DecidableEq Q] [DecidableEq R] [Fintype R] [Fintype D]
variable (B : Machine A Q E F) (C : Machine A R D F)

def compute : List A → Q → ℕ → F
  | [],q,n => B.final q (decide (0<n))
  | a::w,q,n => ∑ e, if B.src e = q ∧ B.letter e = a ∧ B.test e = decide (0<n) ∧
      (B.move e = .down → 0<n) then B.weight e * compute w (B.dst e) ((B.move e).next n) else 0

def evaluate (w : List A) := ∑ q, B.init q * B.compute w q 0

omit [Fintype Q] [Fintype A] in
theorem compute_correct (w : List A) (q : Q) (n : ℕ) :
    B.compute w q n = B.run w B.finish q n := by
  induction w generalizing q n with
  | nil => rfl
  | cons a w ih =>
    rw [compute,run_cons,sum_filter]
    apply sum_congr rfl
    intro e _
    simp only [enabled,ih,smul_eq_mul]
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm

omit [Fintype A] in
theorem evaluate_correct (w : List A) : B.evaluate w = B.value w := by
  simp only [value,start_sum,evaluate,compute_correct,smul_eq_mul]

variable [DecidableEq F]

def checkWords (N : ℕ) : Bool := decide (∀ n : Fin (N+1), ∀ w : Fin n.val → A,
    B.evaluate (List.ofFn w) = C.evaluate (List.ofFn w))

def equivalent : Bool :=
  B.checkWords C (cutoff (Fintype.card Q + Fintype.card R) 1)

theorem equivalent_correct : B.equivalent C = true ↔ B.value = C.value := by
  unfold equivalent checkWords
  rw [decide_eq_true_eq]
  simp only [evaluate_correct]
  constructor
  · intro all
    by_contra ne
    obtain ⟨w,first,len,_⟩ := B.realtime_bound C ne
    have h := all ⟨w.length,Nat.lt_succ_of_le len⟩ w.get
    rw [List.ofFn_get] at h
    exact first.1 (sub_eq_zero.mpr h)
  intro h n w
  rw [h]

end Woca.Machine
