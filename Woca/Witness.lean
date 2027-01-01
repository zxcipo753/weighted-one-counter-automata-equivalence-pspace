module
public import Woca.Machine

@[expose] public section

namespace Woca
open Finset Module
noncomputable section

def block (p b : ℕ) := 4*b*p^2+2
def height (p b : ℕ) := p*(2*b*block p b+1)
def budget (p b : ℕ) := (height p b + 1)*block p b
def grammarSize (p : ℕ) := 11*(p+1)^2
def branchSize (p b : ℕ) := grammarSize p * (block p b)^2
def cutoff (p b : ℕ) := branchSize p b * 2^(branchSize p b-2) * (4*budget p b+1)^2
def steps (p b : ℕ) := 4*grammarSize p*2^(grammarSize p)*(cutoff p b+1)

theorem strict_threshold (p b : ℕ) (hb : 1 ≤ b) :
    p^2*(2*b*block p b+1) < block p b*(block p b+1)/2 := by
  generalize he : block p b = L
  have eq : L*(L+1) = 2*(p^2*(2*b*L+1)) + (3*L-2*p^2) := by
    have ge : 2*p^2 ≤ 3*L := by
      rw [← he,block]
      nlinarith [Nat.mul_le_mul_right (p^2) hb]
    have aux : L*(L+1)+2*p^2 = 2*(p^2*(2*b*L+1)) + 3*L := by rw [← he,block]; ring
    omega
  have ge : 2*p^2+2 ≤ 3*L := by
    rw [← he, block]
    nlinarith [Nat.mul_le_mul_right (p^2) hb]
  omega

namespace Machine
variable {A Q E R D F : Type*} [Field F]
variable (B : Machine A Q E F) (C : Machine A R D F)
open scoped Classical

def difference : Machine A (Q ⊕ R) (E ⊕ D) F where
  src := Sum.map B.src C.src
  dst := Sum.map B.dst C.dst
  letter := Sum.elim B.letter C.letter
  test := Sum.elim B.test C.test
  move := Sum.elim B.move C.move
  weight := Sum.elim B.weight C.weight
  init := Sum.elim B.init (-C.init)
  final := Sum.elim B.final C.final

variable [Fintype E] [Fintype D]
theorem difference_run (w : List A) :
    (∀ q h, (B.difference C).tailValue (.inl q) h w = B.tailValue q h w) ∧
    (∀ q h, (B.difference C).tailValue (.inr q) h w = C.tailValue q h w) := by
  unfold tailValue
  induction w with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a w ih =>
    obtain ⟨l,r⟩ := ih
    constructor <;> intro q h <;>
      simp only [run_cons, sum_filter, Fintype.sum_sum_type] <;>
      simp [enabled,difference] at l r ⊢ <;> simp [l,r] <;>
      apply sum_congr rfl <;> intro e _ <;> split <;> grind

variable [Fintype Q] [Fintype R]
theorem difference_value : (B.difference C).value = B.value - C.value := by
  funext w
  obtain ⟨l,r⟩ := difference_run B C w
  unfold tailValue at l r
  simp only [value,start_sum,Pi.sub_apply,Fintype.sum_sum_type,l,r]
  simp [difference,sub_eq_add_neg]

/-- The description clause of Theorem 1 for two real-time machines. -/
theorem first_description [Finite A] [LinearOrder A] (ne : B.value ≠ C.value) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, First (B.value - C.value) w ∧
      ∃ u v, Description (block p 1) w u v ∧ u ≤ budget p 1 ∧ v ≤ 3*budget p 1 := by
  intro p
  obtain ⟨U,finite,hd,hr⟩ := (B.difference C).realtime_quotient (block p 1)
  rw [difference_value, Fintype.card_sum] at hr
  rw [Fintype.card_sum] at hd
  have d : finrank F U ≤ height p 1 := by simpa [height,p] using hd
  have r := strict_threshold p 1 le_rfl
  rw [Nat.mul_one] at r
  exact context_criterion U d (hr.trans_lt r) (sub_ne_zero.mpr ne)

end Machine
end
end Woca
