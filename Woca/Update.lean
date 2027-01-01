module
public import Woca.Radius

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Matrix
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q]
variable (B : Machine (Option A) Q E F)

def stride (e : E) := (code (B.move e)).val

omit [Fintype Q] [Fintype E] [Field F] in
theorem stride_le (e : E) : B.stride e ≤ 2 := Nat.le_of_lt_succ (Fin.isLt _)

def matchesEdge (a : Option A) (s r : Q) (e : E) :=
  B.src e = s ∧ B.letter e = a ∧ B.test e = true ∧ B.dst e = r

omit [Fintype Q] [Fintype E] [Field F] in
theorem high_move (e : E) (a : Option A) (q r : Q) (h j : ℕ) (big : 1 < j) :
    (B.enabled a q h e ∧ B.dst e = r ∧ (B.move e).next h = j) ↔
      B.matchesEdge a q r e ∧ h = j+1-B.stride e := by
  have b := B.stride_le e
  by_cases ph : 0 < h
  · simp only [enabled,matchesEdge,ph,decide_true,implies_true,and_true,stride]
    cases B.move e <;> simp [Move.next,code] <;> grind
  have := (B.move e).bounds h
  have ne : h ≠ j+1-B.stride e := by omega
  simp [ne,show (B.move e).next h ≠ j by omega]

theorem run_spike (a : Option A) (r : Q) (j : ℕ) (big : 1 < j) :
    B.run [a] (spike (F := F) r j) =
      ∑ s, ∑ e, if B.matchesEdge a s r e then
        B.weight e • spike s (j+1-B.stride e) else 0 := by
  funext q h
  rw [run_cons,sum_filter]
  simp only [Finset.sum_apply,Pi.smul_apply,ite_apply,Pi.zero_apply,spike,run,
    LinearMap.id_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem q (mem_univ _)]
  · apply sum_congr rfl
    intro e _
    have := B.high_move e a q r h j big
    split_ifs <;> grind
  intro s _ ne
  simp [Ne.symm ne]

/-- The height exponent is displaced by one to avoid negative powers.
Every edge, silent or reading, receives the same step marker. -/
def transfer (a : Option A) : Matrix Q Q (Bi F) :=
  Matrix.of fun s r => ∑ e, if B.matchesEdge a s r e then
    Polynomial.C (Polynomial.X * Polynomial.C (B.weight e)) * Polynomial.X ^ B.stride e else 0

omit [Fintype Q] in
theorem transfer_bound (a : Option A) (s r : Q) :
    (B.transfer a s r).natDegree ≤ 2 := by
  unfold transfer
  rw [Matrix.of_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  split
  · apply (Polynomial.natDegree_mul_le).trans
    simpa only [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add] using B.stride_le e
  simp

def pushed (x : List A) (a : Option A) (r : Q) : Rows F :=
  PowerSeries.mk fun j => B.post x (B.run [a] (spike r j))

theorem pushed_coeff (x : List A) (a : Option A) (r : Q) (j : ℕ) :
    coeff j (B.pushed x a r) = B.post x (B.run [a] (spike r j)) := by simp [pushed]

theorem last_sum (x : List A) (a : A) (r : Q) :
    B.front (x++[a]) r = C X *
      (B.pushed (x++[a]) none r + B.pushed x (some a) r) := by
  apply PowerSeries.ext
  intro j
  rw [front_coeff,coeff_C_mul,map_add,pushed_coeff,pushed_coeff,post_last]

def embMat [DecidableEq Q] : Matrix Q Q (Bi F) →+* Matrix Q Q (Rows F) := expandZ.mapMatrix

theorem update_high [DecidableEq Q] (a : Option A) (x : List A) (r : Q) :
    Low 2 (C X * (X * B.pushed x a r) -
      (B.front x ᵥ* embMat (B.transfer a)) r) := by
  intro k big
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [map_sub,sub_eq_zero,coeff_C_mul,show X * B.pushed x a r = B.pushed x a r * X^1 by ring,
    coeff_mul_X_pow _ 1 j,pushed_coeff,run_spike _ _ _ _ (by omega)]
  simp only [vecMul,dotProduct,embMat,RingHom.mapMatrix_apply,Matrix.map_apply,transfer,
    Matrix.of_apply,map_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro e _
  by_cases he : B.matchesEdge a s r e
  · simp only [he,ite_true,map_smul,map_mul,map_pow,expandZ_C,expandZ_X,
      Polynomial.coe_X,Polynomial.coe_C,← mul_assoc,coeff_mul_X_pow',
      ite_eq_left (show B.stride e ≤ j+1 by have := B.stride_le e; omega),
      coeff_mul_C,front_coeff,PowerSeries.smul_eq_C_mul]
    ring
  simp [he]

end
end Woca.Machine
