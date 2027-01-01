module
public import Woca.Graded
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace Woca.Gap
open Finset Matrix
open MvPolynomial (totalDegree_mul mem_restrictTotalDegree)
noncomputable section
variable {ι J σ F R : Type*} [Field F] [CommRing R] [Algebra F R]

theorem degree_sum (s : Finset ι) (f : ι → MvPolynomial J F) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n := by
  apply (mem_restrictTotalDegree _ _ _).mp
  exact Submodule.sum_mem _ (fun i hi => (mem_restrictTotalDegree _ _ _).mpr (h i hi))

theorem degree_product (s : Finset ι) (f : ι → MvPolynomial J F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

section Determinants
variable [Fintype σ] [DecidableEq σ]

theorem degree_det (A : Matrix σ σ (MvPolynomial J F)) (d : σ → ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ d i) : A.det.totalDegree ≤ ∑ i, d i := by
  rw [← det_transpose,det_apply]
  apply degree_sum
  intro p _
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  exact (degree_product _ _).trans (sum_le_sum fun i _ => h _ _)

theorem affine_det (A : Matrix σ σ (MvPolynomial J F))
    (h : ∀ i j, (A i j).totalDegree ≤ 1) : A.det.totalDegree ≤ Fintype.card σ := by
  simpa using degree_det A (fun _ => 1) h

theorem affine_adj (A : Matrix σ σ (MvPolynomial J F))
    (h : ∀ i j, (A i j).totalDegree ≤ 1) (i j : σ) :
    (A.adjugate i j).totalDegree + 1 ≤ Fintype.card σ := by
  rw [adjugate_apply]
  let d := fun r => if r = j then 0 else 1
  have e : (∑ r, d r) + 1 = Fintype.card σ := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    have b : (∑ r ∈ univ.erase j, d r) = ∑ _r ∈ univ.erase j, 1 :=
      sum_congr rfl fun _ hr => ite_eq_right (mem_erase.mp hr).1
    have pos := Fintype.card_pos_iff.mpr (Nonempty.intro j)
    rw [b,sum_const,card_erase_of_mem (mem_univ j),card_univ,show d j = 0 by simp [d]]
    simp; omega
  rw [← e]
  apply Nat.add_le_add_right
  apply degree_det
  intro r c
  by_cases he : r = j
  · subst r
    rw [updateRow_self,Pi.single_apply]
    split <;> simp
  · rw [updateRow_ne he, show d r = 1 from ite_eq_right he]
    exact h _ _

end Determinants

/-- `lag` is the number of marked letters. `saved` tracks the degree saved
by using cofactors in place of determinants. -/
def Cleared (φ : MvPolynomial J F →ₐ[F] R) (z D : R) (lag saved cap : ℕ) (x : R) :=
  ∃ P, P.totalDegree + saved ≤ cap ∧ D*x = φ P * z^lag

namespace Cleared
variable {φ : MvPolynomial J F →ₐ[F] R} {z D E x y : R} {n m a b c d : ℕ}

theorem sum (s : Finset ι) (f : ι → R) (space : a ≤ c)
    (h : ∀ i ∈ s, Cleared φ z D n a c (f i)) : Cleared φ z D n a c (∑ i ∈ s, f i) := by
  classical
  choose! P hp he using h
  refine ⟨∑ i ∈ s, P i,?_,?_⟩
  · have e := degree_sum s P (c-a) (fun i hi => by have := hp i hi; omega)
    omega
  rw [map_sum,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl he

theorem mul (hx : Cleared φ z D n a c x) (hy : Cleared φ z E m b d y) :
    Cleared φ z (D*E) (n+m) (a+b) (c+d) (x*y) := by
  obtain ⟨P,hP,hx⟩ := hx
  obtain ⟨Q,hQ,hy⟩ := hy
  refine ⟨P*Q,by have := totalDegree_mul P Q; omega,?_⟩
  rw [map_mul,pow_add,mul_mul_mul_comm D,hx,hy,mul_mul_mul_comm]

theorem scale (hx : Cleared φ z D n a c x) (r : F) :
    Cleared φ z D n a c (algebraMap F R r * x) := by
  obtain ⟨P,hP,hx⟩ := hx
  refine ⟨MvPolynomial.C r * P,?_,?_⟩
  · have := totalDegree_mul (MvPolynomial.C r) P
    rw [MvPolynomial.totalDegree_C] at this
    omega
  rw [map_mul,show φ (MvPolynomial.C r) = algebraMap F R r from φ.commutes r,mul_left_comm,hx,mul_assoc]

theorem pad [DecidableEq ι] (s t : Finset ι) (sub : s ⊆ t) (δ : ι → MvPolynomial J F)
    (bound : ∀ i, (δ i).totalDegree ≤ b)
    (hx : Cleared φ z (∏ i ∈ s, φ (δ i)) n a (s.card*b) x) :
    Cleared φ z (∏ i ∈ t, φ (δ i)) n a (t.card*b) x := by
  obtain ⟨P,hP,hx⟩ := hx
  refine ⟨(∏ i ∈ t \ s, δ i)*P,?_,?_⟩
  · have eq := congrArg (· * b) (card_sdiff_add_card_eq_card sub)
    rw [add_mul] at eq
    have bd := (degree_product (t \ s) δ).trans (sum_le_sum (fun i _ => bound i))
    rw [sum_const,smul_eq_mul] at bd
    have := totalDegree_mul (∏ i ∈ t \ s, δ i) P
    omega
  rw [← prod_sdiff sub,map_mul,map_prod,mul_assoc,hx,mul_assoc]

theorem solve [Fintype σ] [DecidableEq σ] (T : Matrix σ σ (MvPolynomial J F))
    (aff : ∀ i j, (T i j).totalDegree ≤ 1) (v : σ → R)
    (h : ∀ i, Cleared φ z D n a c ((φ.mapMatrix T).mulVec v i)) (i : σ) :
    Cleared φ z (φ T.det*D) n (a+1) (c+Fintype.card σ) (v i) := by
  let w := (φ.mapMatrix T).mulVec v
  choose P hp he using h
  refine ⟨T.adjugate.mulVec P i,?_,?_⟩
  · have bd : (T.adjugate.mulVec P i).totalDegree ≤ c+Fintype.card σ-(a+1) := by
      apply degree_sum
      intro j _
      have := affine_adj T aff i j
      have := hp j
      apply (totalDegree_mul (T.adjugate i j) (P j)).trans
      omega
    have := affine_adj T aff i i
    have := hp i
    omega
  have aux : (φ.mapMatrix T).adjugate.mulVec w = φ T.det • v := by
    unfold w
    rw [mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,AlgHom.map_det]
  calc
    _ = D * ((φ.mapMatrix T).adjugate.mulVec w i) := by
      rw [aux,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm]
    _ = _ := by
      rw [← AlgHom.map_adjugate,AlgHom.mapMatrix_apply]
      simp only [mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm,show D*w j = φ (P j)*z^n from he j,mul_assoc]

end Cleared
end
end Woca.Gap
