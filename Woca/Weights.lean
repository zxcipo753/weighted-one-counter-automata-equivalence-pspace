module
public import Woca.Power

@[expose] public section
namespace Woca.Space
open Machine Finset

def digits (x : ℕ) := Nat.log 2 x + 1
def precision (x : ℚ) := max (digits x.num.natAbs) (digits x.den)

theorem digits_lt (x : ℕ) : x < 2^digits x := Nat.lt_pow_succ_log_self (by decide) _

/-- A polynomial exponent dominating the absolute row sum after clearing denominators. -/
def scaleBits (s : ℕ) := s*s+s+s+1

variable {A Q E : Type} (B : Machine (Option A) Q E ℚ)
variable [Fintype Q] [Fintype E] [Fintype A]

def width := univ.sup fun i => precision (B.original i)

/-- Count the alphabet, explicit control table and weight slots, and the
maximum binary field width. The latter is bounded by the total input bits. -/
def input := Fintype.card A + Fintype.card Q + Fintype.card (Slot Q E) + width B + 1

theorem table_size : Fintype.card (Slot Q E) ≤ input B := (Nat.le_add_left _ (Fintype.card A + Fintype.card Q)).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))

theorem state_size : Fintype.card Q ≤ input B := ((Nat.le_add_left _ (Fintype.card A)).trans (Nat.le_add_right _ (Fintype.card (Slot Q E)))).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))

theorem letter_size : Fintype.card A ≤ input B := ((Nat.le_add_right _ (Fintype.card Q)).trans (Nat.le_add_right _ (Fintype.card (Slot Q E)))).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))

theorem field_bound (i : Slot Q E) :
    (B.original i).num.natAbs < 2^input B ∧ (B.original i).den < 2^input B := by
  have h : precision (B.original i) ≤ width B :=
    le_sup (f := fun j => precision (B.original j)) (mem_univ i)
  have g : precision (B.original i) ≤ input B := h.trans (by unfold input; omega)
  exact ⟨(digits_lt _).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans g)),
    (digits_lt _).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans g))⟩

theorem product_bound (S : Finset (Slot Q E)) :
    ∏ i ∈ S, (B.original i).den ≤ 2^(input B * input B) := by
  calc
    _ ≤ ∏ _ ∈ S, 2^input B := prod_le_prod fun i _ => (field_bound B i).2.le
    _ = 2^(input B * S.card) := by rw [prod_const,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((card_le_univ _).trans (table_size B)))

theorem weight_bound (i : Slot Q E) :
    (B.scaled i).natAbs ≤ 2^(input B * input B+input B) := by
  rw [scaled,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (product_bound B univ)) (field_bound B i).1.le

theorem strict_row : B.rowSize < 2^scaleBits (input B) := by
  let s := input B
  calc
    _ ≤ ∑ _ : Slot Q E, 2^(s*s+s) := sum_le_sum fun i _ => weight_bound B i
    _ = Fintype.card (Slot Q E)*2^(s*s+s) := by simp
    _ ≤ 2^s * 2^(s*s+s) := Nat.mul_le_mul_right _ ((table_size B).trans Nat.lt_two_pow_self.le)
    _ < _ := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by unfold scaleBits s; omega)

end Woca.Space
