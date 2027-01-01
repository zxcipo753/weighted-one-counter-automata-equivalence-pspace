module
public import Woca.Branch
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace Woca.OrderBound
open Finset PowerSeries
open MvPolynomial (aeval)
noncomputable section

variable {σ I F : Type*} [Fintype σ] [Field F]

/-- At degree n, subtract a linear prediction from the lower coefficients.
The resulting functional kills every polynomial of insufficient degree. -/
theorem filter_coeff {y : σ → PowerSeries F} {β : σ → σ → σ → F} {b : σ → F}
    (h : Branch b β y) (n : ℕ) :
    ∃ φ : PowerSeries F →ₗ[F] F,
      (∀ x, (∀ j < n, coeff j x = 0) → φ x = coeff n x) ∧
      ∀ P : MvPolynomial σ F, 2^(Fintype.card σ - 1)*P.totalDegree < n →
        φ (aeval y P) = 0 := by
  by_cases nz : n = 0
  · exact ⟨coeff n,fun _ _ => rfl,fun _ lt => False.elim (by omega)⟩
  let C := 2^(Fintype.card σ-1)
  have cp : 0 < C := Nat.two_pow_pos _
  let d := (n-1)/C
  have cd : C*d < n := by
    have := Nat.mul_div_le (n-1) C
    unfold d
    omega
  let V := (MvPolynomial.restrictTotalDegree σ F d).map (aeval y).toLinearMap
  let jet : PowerSeries F →ₗ[F] (Fin n → F) := LinearMap.pi fun i => coeff i.val
  let J := jet.comp V.subtype
  have inj : LinearMap.ker J = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,hx⟩ hz
    obtain ⟨P,hP,rfl⟩ := hx
    apply Subtype.ext
    change aeval y P = 0
    by_contra ne
    have small := (branch_order h P d ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP) ne).trans_lt cd
    exact coeff_order ne (congrFun hz ⟨_,small⟩)
  refine ⟨(coeff n).comp (LinearMap.id - V.subtype.comp (J.leftInverse.comp jet)),?_,?_⟩
  · intro x hx
    have zero : jet x = 0 := funext fun i => hx _ i.isLt
    simp [zero]
  intro P hp
  have deg : P.totalDegree ≤ d := by
    apply (Nat.le_div_iff_mul_le cp).mpr
    rw [Nat.mul_comm]
    exact Nat.le_sub_one_of_lt hp
  let x : V := ⟨aeval y P, P,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr deg,rfl⟩
  change coeff n (x.val - (J.leftInverse (J x)).val) = 0
  rw [LinearMap.leftInverse_apply_of_inj inj,sub_self,map_zero]

variable [Fintype I]

def slice (d : I × σ →₀ ℕ) (i : I) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => d (i,j))

/-- The array of coefficients of a polynomial evaluated in independent
variables, obtained by distributing monomials over their respective branches. -/
def independentCoeff (y : I → σ → PowerSeries F) (P : MvPolynomial (I × σ) F)
    (a : I → ℕ) : F :=
  ∑ d ∈ P.support, P.coeff d *
    ∏ i, coeff (a i) (aeval (y i) (MvPolynomial.monomial (slice d i) (1 : F)))

theorem slice_bound (P : MvPolynomial (I × σ) F) {d : I × σ →₀ ℕ} (hd : d ∈ P.support) :
    (∑ i, (MvPolynomial.monomial (slice d i) (1 : F)).totalDegree) ≤ P.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type] at h
  simp only [MvPolynomial.totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ (fun (_ : σ) (e : ℕ) => e) (fun _ => rfl)]
  exact h

/-- Replacing an extraction functional by a filtered one at a minimal
multi-index leaves its value unchanged. -/
theorem tensor_minimum {T : Type*} (t : Finset T) (w : T → F)
    (v : T → I → PowerSeries F) (a : I → ℕ)
    (minor : ∀ b : I → ℕ, (∑ i, b i) < ∑ i, a i →
      (∑ d ∈ t, w d * ∏ i, coeff (b i) (v d i)) = 0)
    (φ : I → PowerSeries F →ₗ[F] F)
    (compat : ∀ i x, (∀ j < a i, coeff j x = 0) → φ i x = coeff (a i) x) :
    (∑ d ∈ t, w d * ∏ i, φ i (v d i)) =
      ∑ d ∈ t, w d * ∏ i, coeff (a i) (v d i) := by
  classical
  let mixed := fun (s : Finset I) (b : I → ℕ) =>
    ∑ d ∈ t, w d * ∏ i, (if i ∈ s then φ i (v d i) else coeff (b i) (v d i))
  have use (s : Finset I) (b : I → ℕ) (small : ∀ i, b i ≤ a i)
      (fixed : ∀ i ∈ s, b i = a i) :
      mixed s b = ∑ d ∈ t, w d * ∏ i, coeff (b i) (v d i) := by
    induction s using Finset.induction_on generalizing b with
    | empty => simp [mixed]
    | @insert j s hj ih =>
      let c := fun d => w d * ∏ i ∈ univ.erase j,
        (if i ∈ s then φ i (v d i) else coeff (b i) (v d i))
      let u := ∑ d ∈ t, c d • v d j
      have factor (r : Finset I) (e : I → ℕ)
          (same : ∀ i, i ≠ j → (i ∈ r ↔ i ∈ s) ∧ e i = b i)
          (ψ : PowerSeries F →ₗ[F] F)
          (how : ∀ x, ψ x = if j ∈ r then φ j x else coeff (e j) x) :
          mixed r e = ψ u := by
        unfold u mixed
        rw [map_sum]
        apply sum_congr rfl
        intro d _
        rw [map_smul,smul_eq_mul,how,← prod_erase_mul _ _ (mem_univ j),← mul_assoc]
        unfold c
        congr 2
        apply prod_congr rfl
        intro i hi
        obtain ⟨hi,he⟩ := same i (mem_erase.mp hi).1
        simp only [he,hi]
      have vanish : ∀ k < a j, coeff k u = 0 := by
        intro k hk
        let e := Function.update b j k
        have other : ∀ i, i ≠ j → e i = b i := fun i hi => by simp [e,hi]
        have less : ∀ i, e i ≤ a i := by
          intro i
          by_cases ee : i = j
          · subst i; simpa [e] using hk.le
          · rw [other i ee]; exact small i
        have lt : (∑ i, e i) < ∑ i, a i :=
          sum_lt_sum (fun i _ => less i) ⟨j,mem_univ _,by simpa [e] using hk⟩
        rw [← factor s e (fun i hi => ⟨Iff.rfl,other i hi⟩) (coeff k) (by simp [hj,e])]
        rw [ih e less (fun i hi => (other i (by rintro rfl; contradiction)).trans
          (fixed i (mem_insert_of_mem hi)))]
        exact minor _ lt
      rw [factor (insert j s) b (fun i hi => ⟨by simp [hi],rfl⟩) (φ j) (by simp),
        compat j u vanish, ← fixed j (mem_insert_self _ _),
        ← factor s b (fun _ _ => ⟨Iff.rfl,rfl⟩) (coeff (b j)) (by simp [hj])]
      exact ih b small (fun i hi => fixed _ (mem_insert_of_mem hi))
  simpa [mixed] using use univ a (fun _ => le_rfl) (fun _ _ => rfl)

theorem independent_order {y : I → σ → PowerSeries F} {β : I → σ → σ → σ → F}
    {b : I → σ → F} (h : ∀ i, Branch (b i) (β i) (y i))
    (P : MvPolynomial (I × σ) F) (M : ℕ) (deg : P.totalDegree ≤ M)
    (nz : ∃ a, independentCoeff y P a ≠ 0) :
    ∃ a, independentCoeff y P a ≠ 0 ∧ (∑ i, a i) ≤ 2^(Fintype.card σ - 1)*M := by
  classical
  have existsN : ∃ n, ∃ a, independentCoeff y P a ≠ 0 ∧ ∑ i, a i = n := by
    obtain ⟨a,ha⟩ := nz
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,ea⟩ := Nat.find_spec existsN
  refine ⟨a,ha,?_⟩
  choose φ compat kill using fun i => filter_coeff (h i) (a i)
  let f := fun (d : I × σ →₀ ℕ) (i : I) => MvPolynomial.monomial (slice d i) (1 : F)
  let v := fun d i => aeval (y i) (f d i)
  have minor (u : I → ℕ) (hu : (∑ i, u i) < ∑ i, a i) : independentCoeff y P u = 0 := by
    by_contra ne
    rw [ea] at hu
    exact Nat.find_min existsN hu ⟨u,ne,rfl⟩
  by_contra! over
  apply ha
  unfold independentCoeff
  rw [← tensor_minimum P.support P.coeff v a minor φ compat]
  apply sum_eq_zero
  intro d hd
  have ex : ∃ i, 2^(Fintype.card σ - 1)*(f d i).totalDegree < a i := by
    by_contra! ge
    have cap := sum_le_sum (s := univ) (fun i _ => ge i)
    rw [← mul_sum] at cap
    exact over.not_ge (cap.trans (Nat.mul_le_mul_left _ ((slice_bound P hd).trans deg)))
  obtain ⟨i,hi⟩ := ex
  rw [prod_eq_zero (mem_univ i) (kill i _ hi),mul_zero]

end
end Woca.OrderBound
