module
public import Woca.Leading
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace Woca.OrderBound
open Finset PowerSeries
open MvPolynomial (aeval totalDegree_mul totalDegree_sub mem_restrictTotalDegree)
noncomputable section
variable {σ F S : Type*} [Fintype σ] [Field F] [CommRing S]

def quad (β : σ → σ → F) : MvPolynomial σ F :=
  ∑ i, ∑ j, MvPolynomial.C (β i j) * (MvPolynomial.X i * MvPolynomial.X j)

theorem quad_degree (β : σ → σ → F) : (quad β).totalDegree ≤ 2 := by
  apply (mem_restrictTotalDegree _ _ _).mp
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply (mem_restrictTotalDegree _ _ _).mpr
  exact (totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_C,zero_add]
    simpa using totalDegree_mul (MvPolynomial.X i : MvPolynomial σ F) (MvPolynomial.X j))

/-- Coordinates of the bilinear map are arbitrary field elements. -/
structure Branch (b : σ → F) (β : σ → σ → σ → F) (y : σ → PowerSeries F) : Prop where
  zero : ∀ i, constantCoeff (y i) = 0
  eq : ∀ i, y i = C (b i)*X + aeval y (quad (β i))

theorem vanish {β : σ → σ → σ → F} {y : σ → PowerSeries F}
    (h : Branch (fun _ => 0) β y) : y = 0 := by
  have div : ∀ n : ℕ, ∀ i, X^n ∣ y i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [h.eq i,map_zero,zero_mul,zero_add,quad,map_sum,pow_succ]
      apply Finset.dvd_sum
      intro j _
      rw [map_sum]
      apply Finset.dvd_sum
      intro k _
      rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (ih j) (X_dvd_iff.mpr (h.zero k))) _
  funext i
  ext n
  exact (X_pow_dvd_iff.mp (div (n+1) i) n (by omega)).trans (map_zero _).symm

omit [Fintype σ] in
theorem poly_congr [Algebra F S] (P : MvPolynomial σ F) (x y : σ → S) (u : S)
    (h : ∀ i, u ∣ x i-y i) : u ∣ aeval x P - aeval y P := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,
      show aeval x f * x i - aeval y f * y i =
      (aeval x f - aeval y f)*x i + aeval y f*(x i-y i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (h i) _)

theorem quad_congr [Algebra F S] (β : σ → σ → F) (x y : σ → S) (u v : S)
    (h : ∀ i, u ∣ x i-y i) (hx : ∀ i, v ∣ x i) (hy : ∀ i, v ∣ y i) :
    u*v ∣ aeval x (quad β) - aeval y (quad β) := by
  simp only [quad,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_sub, show x i*x j - y i*y j = (x i-y i)*x j + (x j-y j)*y i by ring]
  exact dvd_mul_of_dvd_right (dvd_add (mul_dvd_mul (h i) (hx j)) (mul_dvd_mul (h j) (hy i))) _

def extend (y : σ → PowerSeries F) (i : σ) :=
  PowerSeries.map (MvPolynomial.C : F →+* MvPolynomial σ F) (y i)

omit [Fintype σ] in
theorem extend_eval (y : σ → PowerSeries F) (P : MvPolynomial σ F) :
    aeval (extend y) P = PowerSeries.map (MvPolynomial.C : F →+* MvPolynomial σ F) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C,algebraMap_apply,algebraMap_apply,map_C]
    rfl
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,map_mul,hf,MvPolynomial.aeval_X,MvPolynomial.aeval_X]; rfl

variable [DecidableEq σ]

def perturb (y : σ → PowerSeries F) (p : σ) (s : ℕ) (i : σ) :=
  extend y i + X^(s+1) * C (if i = p then 0 else MvPolynomial.X i)

def equation (β : σ → σ → σ → F) (i : σ) := MvPolynomial.X i - quad (β i)

omit [Fintype σ] in
theorem close (y : σ → PowerSeries F) (p : σ) (s : ℕ) (i : σ) :
    X^(s+1) ∣ perturb y p s i - extend y i := by
  simp [perturb]

theorem transverse_error {y : σ → PowerSeries F} {β : σ → σ → σ → F} {b : σ → F}
    (h : Branch b β y) (p : σ) (s : ℕ) (i : σ) :
    X^(s+1+1) ∣ aeval (perturb y p s) (equation β i) -
      (C (MvPolynomial.C (b i))*X + X^(s+1)*C (if i = p then 0 else MvPolynomial.X i)) := by
  have e : extend y i = C (MvPolynomial.C (b i))*X + aeval (extend y) (quad (β i)) := by
    rw [extend_eval]
    unfold extend
    rw [h.eq i,map_add,map_mul,map_C,map_X]
  have hy (j : σ) : X ∣ extend y j := by
    obtain ⟨u,hu⟩ := X_dvd_iff.mpr (h.zero j)
    exact ⟨PowerSeries.map MvPolynomial.C u,by rw [extend,hu,map_mul,map_X]⟩
  have hx (j : σ) : X ∣ perturb y p s j :=
    dvd_add (hy j) (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have z := quad_congr (β i) _ _ _ _ (close y p s) hx hy
  rw [pow_succ _ (s+1),equation,map_sub,MvPolynomial.aeval_X]
  have pert : perturb y p s i =
      extend y i + X^(s+1)*C (if i = p then 0 else MvPolynomial.X i) := rfl
  rw [pert,e]
  convert dvd_neg.mpr z using 1
  ring

omit [Fintype σ] in
theorem perturb_lead (P : MvPolynomial σ F) (y : σ → PowerSeries F) (p : σ) :
    let s := (aeval y P).order.toNat
    Lead (aeval (perturb y p s) P) s (MvPolynomial.C (coeff s (aeval y P))) := by
  intro s
  apply Lead.change (x := aeval (extend y) P) _ (poly_congr _ _ _ _ (close y p s))
  rw [extend_eval]
  obtain ⟨u,hu⟩ : X^s ∣ aeval y P := X_pow_order_dvd
  refine ⟨PowerSeries.map MvPolynomial.C u,by rw [hu,map_mul,map_pow,map_X],?_⟩
  have eq : coeff s (aeval y P) = constantCoeff u := (Lead.value ⟨u,hu,rfl⟩)
  rw [eq,← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff]

def parameter (β : σ → σ → σ → F) (b : σ → F) (p : σ) :=
  MvPolynomial.C (b p)⁻¹ * equation β p

theorem parameter_error {y : σ → PowerSeries F} {β : σ → σ → σ → F} {b : σ → F}
    (h : Branch b β y) (p : σ) (hp : b p ≠ 0) (s : ℕ) :
    X^(s+1+1) ∣ aeval (perturb y p s) (parameter β b p) - X := by
  have e := transverse_error h p s p
  rw [ite_eq_left rfl,map_zero,mul_zero,add_zero] at e
  rw [parameter,map_mul,MvPolynomial.aeval_C,algebraMap_apply]
  change _ ∣ C (MvPolynomial.C (b p)⁻¹) * _ - X
  have eq : C (MvPolynomial.C (b p)⁻¹) *
      (C (MvPolynomial.C (b p)) * (X : PowerSeries (MvPolynomial σ F))) = X := by
    rw [← mul_assoc,← map_mul,← map_mul,inv_mul_cancel₀ hp,map_one,map_one,one_mul]
  have res := dvd_mul_of_dvd_right e (C (MvPolynomial.C (b p)⁻¹))
  rw [mul_sub,eq] at res
  exact res

omit [DecidableEq σ] in
theorem equation_degree (β : σ → σ → σ → F) (i : σ) :
    (equation β i).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (quad_degree _))

omit [Fintype σ] [DecidableEq σ] in
theorem eliminate {q a b x z r : S} (e : q ∣ a - (b*x+z)) (f : q ∣ b*(r-x)) :
    q ∣ a - b*r - z := by
  rw [show a - b*r - z = a - (b*x+z) - b*(r-x) by ring]
  exact dvd_sub e f

theorem transverse_lead {y : σ → PowerSeries F} {β : σ → σ → σ → F} {b : σ → F}
    (h : Branch b β y) (p : σ) (hp : b p ≠ 0) (s : ℕ) (i : σ) (hi : i ≠ p) :
    Lead (aeval (perturb y p s) (equation β i - MvPolynomial.C (b i)*parameter β b p))
      (s+1) (MvPolynomial.X i) := by
  have e := transverse_error h p s i
  rw [ite_eq_right hi] at e
  have aux := dvd_mul_of_dvd_right (parameter_error h p hp s) (C (MvPolynomial.C (b i)))
  rw [map_sub,map_mul,MvPolynomial.aeval_C,algebraMap_apply]
  exact Lead.change ⟨C (MvPolynomial.X i),rfl,by simp⟩ (eliminate e aux)

omit [DecidableEq σ] in
theorem branch_order {y : σ → PowerSeries F} {β : σ → σ → σ → F} {b : σ → F}
    (h : Branch b β y) (P : MvPolynomial σ F) (m : ℕ)
    (deg : P.totalDegree ≤ m) (nz : aeval y P ≠ 0) :
    (aeval y P).order.toNat ≤ 2^(Fintype.card σ - 1)*m := by
  classical
  let s := (aeval y P).order.toNat
  by_cases sz : s = 0
  · exact (show (aeval y P).order.toNat = 0 from sz).trans_le (Nat.zero_le _)
  have nonconst : ∀ c : F, aeval y P ≠ C c := by
    intro c he
    apply nz
    rw [he]
    have div : X^s ∣ aeval y P := X_pow_order_dvd
    have hz := X_dvd_iff.mp (dvd_trans (dvd_pow_self _ sz) div)
    rw [he,constantCoeff_C] at hz
    rw [hz,map_zero]
  have mp : 0 < m := by
    by_contra! hm
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
    apply nonconst (MvPolynomial.constantCoeff P)
    conv => lhs; rw [eq,MvPolynomial.aeval_C,algebraMap_apply]
    rfl
  have ex : ∃ p, b p ≠ 0 := by
    by_contra! zero
    rw [show b = fun _ => 0 from funext zero] at h
    have yz := vanish h
    have const (f : MvPolynomial σ F) : ∃ c : F, aeval y f = C c := by
      induction f using MvPolynomial.induction_on with
      | C c => exact ⟨c,by rw [MvPolynomial.aeval_C,algebraMap_apply]; rfl⟩
      | add f g hf hg =>
        obtain ⟨a,ha⟩ := hf
        obtain ⟨c,hc⟩ := hg
        exact ⟨a+c,by rw [map_add,ha,hc,map_add]⟩
      | mul_X f i _ => exact ⟨0,by rw [map_mul,MvPolynomial.aeval_X,yz]; simp⟩
    obtain ⟨c,hc⟩ := const P
    exact nonconst c hc
  obtain ⟨p,hp⟩ := ex
  let R := parameter β b p
  let g := fun i => if i = p then P else equation β i - MvPolynomial.C (b i)*R
  let d := fun i => if i = p then m else 2
  have dp : ∀ i, 0 < d i := by intro i; unfold d; split <;> omega
  have dg : ∀ i, (g i).totalDegree ≤ d i := by
    intro i
    dsimp [g,d]
    split
    · exact deg
    · apply (totalDegree_sub _ _).trans
      apply max_le (equation_degree _ _)
      apply (totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C,zero_add]
      unfold R parameter
      apply (totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C,zero_add]
      exact equation_degree _ _
  have result : s ≤ ∏ i, d i := by
    apply packing dp g dg R
    apply packet_independent p g R (aeval (perturb y p s)) s (coeff s (aeval y P))
      (coeff_order nz)
    · simpa [g] using perturb_lead P y p
    · intro i hi
      simpa [g,hi,R] using transverse_lead h p hp s i hi
    · apply Lead.change (x := X) ⟨1,by simp,by simp⟩
      exact dvd_trans (pow_dvd_pow _ (show 1+1 ≤ s+1+1 by omega)) (parameter_error h p hp s)
  rw [← prod_erase_mul _ _ (mem_univ p)] at result
  have e : ∏ i ∈ univ.erase p, d i = ∏ _i ∈ univ.erase p, 2 :=
    prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [e,prod_const,card_erase_of_mem (mem_univ p),card_univ,show d p = m by simp [d]] at result
  exact result

end
end Woca.OrderBound
