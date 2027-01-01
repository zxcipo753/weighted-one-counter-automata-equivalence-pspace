module
public import Woca.Packing
public import Mathlib.RingTheory.PowerSeries.Order

@[expose] public section

namespace Woca.OrderBound
open Finset PowerSeries
noncomputable section

variable {S : Type*} [CommRing S]

/-- A lower order bound together with the coefficient at the boundary.
The specified coefficient may be zero. -/
def Lead (x : PowerSeries S) (n : ℕ) (a : S) :=
  ∃ y, x = X^n * y ∧ constantCoeff y = a

namespace Lead
variable {x y : PowerSeries S} {n m : ℕ} {a b : S}

theorem at_zero (x : PowerSeries S) : Lead x 0 (constantCoeff x) :=
  ⟨x,by simp,rfl⟩

theorem mul (hx : Lead x n a) (hy : Lead y m b) : Lead (x*y) (n+m) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,by rw [pow_add]; ring,map_mul _ _ _⟩

theorem pow (hx : Lead x n a) (k : ℕ) : Lead (x^k) (n*k) (a^k) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^k,by rw [mul_pow,pow_mul],map_pow _ _ _⟩

theorem prod {ι : Type*} (t : Finset ι) (x : ι → PowerSeries S) (n : ι → ℕ) (a : ι → S)
    (hs : ∀ i ∈ t, Lead (x i) (n i) (a i)) :
    Lead (∏ i ∈ t, x i) (∑ i ∈ t, n i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (hs i (mem_insert_self _ _)).mul (ih fun j hj => hs j (mem_insert_of_mem hj))

theorem value (hx : Lead x n a) : coeff n x = a := by
  obtain ⟨u,rfl,rfl⟩ := hx
  simp [coeff_X_pow_mul',coeff_zero_eq_constantCoeff]

theorem lower (hx : Lead x n a) (lt : m < n) : coeff m x = 0 := by
  obtain ⟨u,rfl,_⟩ := hx
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ lt

theorem change (hx : Lead x n a) (h : X^(n+1) ∣ y-x) : Lead y n a := by
  obtain ⟨u,hu,hc⟩ := hx
  obtain ⟨v,hv⟩ := h
  refine ⟨u+X*v,?_,by simp [hc]⟩
  rw [sub_eq_iff_eq_add.mp hv,hu,pow_succ]
  ring

end Lead

variable {σ F : Type*} [Field F]
open MvPolynomial (aeval)

theorem distinct_leads {ι V : Type*} [AddCommGroup V] [Module F V]
    (f : ι → V) (φ : V →ₗ[F] PowerSeries (MvPolynomial σ F))
    (n : ι → ℕ) (m : ι → σ →₀ ℕ) (c : ι → F)
    (nz : ∀ i, c i ≠ 0)
    (lead : ∀ i, Lead (φ (f i)) (n i) (MvPolynomial.monomial (m i) (c i)))
    (inj : ∀ i j, n i = n j → m i = m j → i = j) :
    LinearIndependent F f := by
  classical
  apply linearIndependent_iff'.mpr
  intro t g eq k hk
  by_contra ne
  obtain ⟨i,hi,min⟩ := (t.filter fun j => g j ≠ 0).exists_min_image n
    ⟨k,mem_filter.mpr ⟨hk,ne⟩⟩
  obtain ⟨hi,gi⟩ := mem_filter.mp hi
  have e := congrArg (fun z => MvPolynomial.lcoeff F (m i) (coeff (n i) (φ z))) eq
  simp only [map_sum,map_smul,coeff_smul,smul_eq_mul,map_zero] at e
  rw [sum_eq_single_of_mem i hi] at e
  · rw [(lead i).value,show MvPolynomial.lcoeff F (m i) (MvPolynomial.monomial (m i) (c i)) = c i from (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_left rfl)] at e
    exact mul_ne_zero gi (nz i) e
  intro j hj neji
  by_cases gz : g j = 0
  · simp [gz]
  rcases (min j (mem_filter.mpr ⟨hj,gz⟩)).eq_or_lt with h|h
  · rw [h,(lead j).value,show MvPolynomial.lcoeff F (m i) (MvPolynomial.monomial (m j) (c j)) = 0 from
      (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_right (fun hm => neji (inj j i h.symm hm))),mul_zero]
  · rw [(lead j).lower h,map_zero,mul_zero]

variable [Fintype σ] [DecidableEq σ]

def omitPower (p : σ) (a : σ → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = p then 0 else a i)

theorem monomial_form (p : σ) (a : σ → ℕ) (c : F) :
    MvPolynomial.monomial (omitPower p a) c =
      (∏ i, (if i = p then MvPolynomial.C c else (MvPolynomial.X i : MvPolynomial σ F)^a i)) := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [← mul_prod_erase _ _ (mem_univ p), ← mul_prod_erase univ
    (fun i => if i = p then MvPolynomial.C c else (MvPolynomial.X i : MvPolynomial σ F)^a i)
    (mem_univ p)]
  simp [omitPower]
  left
  apply prod_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1]

theorem packet_independent (p : σ) (g : σ → MvPolynomial σ F) (R : MvPolynomial σ F)
    (φ : MvPolynomial σ F →ₐ[F] PowerSeries (MvPolynomial σ F)) (s : ℕ) (c : F)
    (hc : c ≠ 0) (main : Lead (φ (g p)) s (MvPolynomial.C c))
    (transverse : ∀ i, i ≠ p → Lead (φ (g i)) (s+1) (MvPolynomial.X i))
    (param : Lead (φ R) 1 1) :
    LinearIndependent F (fun z : (σ → ℕ) × Fin s => packet g R z.1 z.2) := by
  let n := fun i => if i = p then s else s+1
  refine distinct_leads _ φ.toLinearMap
    (fun z => (∑ i, n i * z.1 i) + z.2.val) (fun z => omitPower p z.1)
    (fun z => c^(z.1 p)) (fun _ => pow_ne_zero _ hc) ?_ ?_
  · rintro ⟨a,j⟩
    simp only [packet,AlgHom.toLinearMap_apply,map_mul,map_pow,map_prod]
    have e := Lead.prod univ (fun i => (φ (g i))^(a i)) (fun i => n i * a i)
      (fun i => if i = p then MvPolynomial.C (c^(a p)) else (MvPolynomial.X i)^a i)
      (by
        intro i _
        by_cases hi : i = p
        · subst i; simpa [n] using main.pow (a p)
        · simpa [n,hi] using (transverse i hi).pow (a i))
    rw [monomial_form]
    simpa only [one_mul,one_pow,mul_one] using e.mul (param.pow j.val)
  · rintro ⟨a,j⟩ ⟨b,k⟩ he hm
    have off (i : σ) (hi : i ≠ p) : a i = b i := by
      simpa [omitPower,hi] using DFunLike.congr_fun hm i
    have same : ∑ i ∈ univ.erase p, n i * a i = ∑ i ∈ univ.erase p, n i * b i :=
      sum_congr rfl (fun i hi => by rw [off i (mem_erase.mp hi).1])
    dsimp only at he
    rw [← sum_erase_add _ _ (mem_univ p),← sum_erase_add univ (fun i => n i*b i) (mem_univ p),
      same,add_assoc,add_assoc,add_left_cancel_iff,show n p = s by simp [n]] at he
    have ap : a p = b p := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with h|h
      · have := Nat.mul_le_mul_left s h
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left s h
        rw [Nat.mul_succ] at this
        omega
    exact Prod.ext (funext fun i => by by_cases hh : i = p; exact hh ▸ ap; exact off i hh)
      (Fin.ext (by rw [ap] at he; exact Nat.add_left_cancel he))

end
end Woca.OrderBound
