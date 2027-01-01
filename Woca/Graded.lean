module
public import Woca.Independent

@[expose] public section

namespace Woca.Gap
open PowerSeries Finset OrderBound
open MvPolynomial (aeval monomial)
noncomputable section
variable {I σ F : Type*} [Field F]

/-- An extra variable X records total length, with a polynomial in the gap tags
as each coefficient. -/
abbrev Gr (I F : Type*) [Field F] := PowerSeries (MvPolynomial I F)

def tag (i : I) : PowerSeries F →+* Gr I F :=
  (rescale (MvPolynomial.X i)).comp (PowerSeries.map MvPolynomial.C)

theorem tag_C (i : I) (c : F) : tag i (C c) = C (MvPolynomial.C c) := by
  apply PowerSeries.ext
  intro n
  simp only [tag,RingHom.comp_apply,coeff_rescale,coeff_map,coeff_C]
  split <;> simp_all

theorem tag_X (i : I) : tag i (X (R := F)) = C (MvPolynomial.X i)*X := by
  rw [tag,RingHom.comp_apply,map_X,rescale_X]

def evalG (y : I → σ → PowerSeries F) :=
  aeval (R := F) (fun a : I × σ => tag a.1 (y a.1 a.2))

variable [Fintype I] [Fintype σ]

theorem evalG_mono (y : I → σ → PowerSeries F) (d : I × σ →₀ ℕ) (c : F) :
    evalG y (monomial d c) = C (MvPolynomial.C c) *
      ∏ i, tag i (aeval (y i) (monomial (slice d i) (1 : F))) := by
  simp only [evalG,MvPolynomial.aeval_monomial,map_one,one_mul,
    Finsupp.prod_fintype _ (fun (i : I × σ) n => tag i.1 (y i.1 i.2)^n) (by simp),
    Finsupp.prod_fintype _ (fun i n => y _ i^n) (by simp),Fintype.prod_prod_type,
    map_prod,map_pow,algebraMap_apply]
  rfl

omit [Fintype σ] in
theorem extract [DecidableEq I] (u : I → PowerSeries F) (d : I →₀ ℕ) (n : ℕ) :
    (coeff n (∏ i, tag i (u i))).coeff d =
      if ∑ i, d i = n then ∏ i, coeff (d i) (u i) else 0 := by
  rw [coeff_prod,MvPolynomial.coeff_sum]
  have term (a : I →₀ ℕ) : (∏ i, coeff (a i) (tag i (u i))) =
      monomial a (∏ i, coeff (a i) (u i)) := by
    simp only [tag,RingHom.comp_apply,coeff_rescale,coeff_map,prod_mul_distrib,
      MvPolynomial.monomial_eq,map_prod,Finsupp.prod_fintype a (fun n e => (MvPolynomial.X n : MvPolynomial I F)^e) (by simp)]
    rw [mul_comm]
  simp only [term,MvPolynomial.coeff_monomial,sum_ite_eq',mem_finsuppAntidiag,subset_univ,and_true]

theorem extract_eval (y : I → σ → PowerSeries F) (P : MvPolynomial (I × σ) F)
    (d : I →₀ ℕ) (n : ℕ) :
    (coeff n (evalG y P)).coeff d =
      if ∑ i, d i = n then independentCoeff y P d else 0 := by
  classical
  conv => lhs; rw [P.as_sum]
  simp only [map_sum,MvPolynomial.coeff_sum,evalG_mono,coeff_C_mul,MvPolynomial.coeff_C_mul,extract]
  split <;> simp_all [independentCoeff]

theorem evalG_cutoff {y : I → σ → PowerSeries F} {β : I → σ → σ → σ → F}
    {b : I → σ → F} (h : ∀ i, Branch (b i) (β i) (y i))
    (P : MvPolynomial (I × σ) F) (M : ℕ) (deg : P.totalDegree ≤ M)
    (nz : evalG y P ≠ 0) :
    ∃ n ≤ 2^(Fintype.card σ-1)*M, coeff n (evalG y P) ≠ 0 := by
  have ex : ∃ a, independentCoeff y P a ≠ 0 := by
    by_contra! zero
    apply nz
    apply PowerSeries.ext
    intro n
    apply MvPolynomial.ext
    intro d
    simp [extract_eval,zero]
  obtain ⟨a,ha,bound⟩ := independent_order h P M deg ex
  refine ⟨_,bound,fun e => ha ?_⟩
  let d := Finsupp.equivFunOnFinite.symm a
  have he := extract_eval y P d (∑ i, a i)
  rw [e,AddMonoidAlgebra.coeff_zero,ite_eq_left (show ∑ i, d i = ∑ i, a i from rfl)] at he
  exact he.symm

end
end Woca.Gap
