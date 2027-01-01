module
public import Woca.Length
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section
namespace Woca
open Finset Module Submodule
noncomputable section
open scoped Classical

variable {F R S M Y : Type*} [Field F] [CommRing R] [CommRing S] [IsDomain S]
variable [AddCommGroup M] [Module F M]

/-- A bound on independent finite selections also supplies finite generation,
even when the available rows are indexed by an infinite set. -/
theorem selection_bound (U : Set M) (k : ℕ)
    (upper : ∀ n, ∀ v : Fin n → M, (∀ i, v i ∈ U) → LinearIndependent F v → n ≤ k) :
    Module.Finite F (span F U) ∧ finrank F (span F U) ≤ k := by
  let P := fun n => ∃ v : Fin n → M, (∀ i, v i ∈ U) ∧ LinearIndependent F v
  let T := (range (k+1)).filter P
  have ne : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
    Fin.elim0,fun i => Fin.elim0 i,linearIndependent_empty_type⟩⟩
  let n := T.max' ne
  obtain ⟨_,v,hv,ind⟩ := mem_filter.mp (T.max'_mem ne)
  have eq : span F U = span F (Set.range v) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono (Set.range_subset_iff.mpr hv))
    intro x hx
    by_contra hn
    have iv := ind.finCons hn
    have mem : ∀ i, (Fin.cons x v : Fin (n+1) → M) i ∈ U := by
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa using hv i
    have le := upper _ _ mem iv
    have h : n+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),_,mem,iv⟩
    exact Nat.not_succ_le_self n (le_max' T _ h)
  rw [eq]
  refine ⟨Module.Finite.span_of_finite _ (Set.finite_range v),(finrank_range_le_card v).trans ?_⟩
  simpa using upper _ _ hv ind

/-- Eliminate one pivot in the coefficient ring. The specialization need
not be defined on the target domain, only on the original entries. -/
theorem lift_independence (f : R →+* F) (g : R →+* S)
    (reflect : ∀ x, g x = 0 → f x = 0) {n : ℕ} (P : Fin n → Y → R)
    (ind : LinearIndependent F (fun i y => f (P i y))) :
    LinearIndependent S (fun i y => g (P i y)) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    obtain ⟨a,ha⟩ : ∃ a, f (P 0 a) ≠ 0 := by
      by_contra! h
      exact ind.ne_zero 0 (funext h)
    let Q : Fin n → Y → R := fun i y => P 0 a * P i.succ y - P i.succ a * P 0 y
    have sub : LinearIndependent F (fun i y => f (Q i y)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      let b : Fin (n+1) → F := Fin.cons (-(∑ j, c j * f (P j.succ a))) (fun j => c j * f (P 0 a))
      have h : ∑ j, b j • (fun y => f (P j y)) = 0 := by
        funext y
        have z := congrFun hc y
        simp only [Q,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sub,map_mul,
          mul_sub,← mul_assoc,sum_sub_distrib] at z
        simp only [b,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Pi.zero_apply,neg_mul,sum_mul]
        rw [add_comm,← sub_eq_add_neg]
        exact z
      have z := Fintype.linearIndependent_iff.mp ind b h i.succ
      simpa [b,ha] using z
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have eq (y) : c 0 * g (P 0 y) + ∑ i : Fin n, c i.succ * g (P i.succ y) = 0 := by
      simpa [Fin.sum_univ_succ,Finset.sum_apply] using congrFun hc y
    have h : ∑ i : Fin n, c i.succ • (fun y => g (Q i y)) = 0 := by
      funext y
      simp only [Q,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sub,map_mul,
        mul_sub,sum_sub_distrib]
      have key (b d) : (∑ i : Fin n, c i.succ * (g (P 0 b) * g (P i.succ d))) =
          g (P 0 b) * (-(c 0 * g (P 0 d))) := by
        rw [← eq_neg_of_add_eq_zero_right (eq d),mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [key,← show (∑ i : Fin n, c i.succ * (g (P 0 y) * g (P i.succ a))) =
          ∑ i : Fin n, c i.succ * (g (P i.succ a) * g (P 0 y)) from
            sum_congr rfl fun _ _ => by ring,key]
      ring
    have tail := Fintype.linearIndependent_iff.mp (ih Q sub) (fun i => c i.succ) h
    intro i
    cases i using Fin.cases with
    | succ j => exact tail j
    | zero =>
      have ng : g (P 0 a) ≠ 0 := fun e => ha (reflect _ e)
      simpa [tail,ng] using eq a

variable {I J : Type*} [Fintype J]

theorem regular_rank (v : I → M) (P : I → J → Polynomial F)
    (link : ∀ n (i : Fin n → I) (c : Fin n → Polynomial F),
      (∑ j, c j • P (i j)) = 0 → (∑ j, (c j).eval 1 • v (i j)) = 0) :
    Module.Finite F (span F (Set.range v)) ∧
      finrank F (span F (Set.range v)) ≤ Fintype.card J := by
  apply selection_bound
  intro n a mem ind
  choose i hi using mem
  have iv : LinearIndependent F (fun j => v (i j)) := by simpa only [hi] using ind
  have ip : LinearIndependent (Polynomial F) (fun j => P (i j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    by_contra hn
    suffices ∀ k, ∀ b : Fin n → Polynomial F, (b j).natDegree = k →
        (∑ l, b l • P (i l)) = 0 → b j ≠ 0 → False from this _ c rfl hc hn
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b deg eq ne
      have e := Fintype.linearIndependent_iff.mp iv _ (link n i b eq)
      have div (l) : Polynomial.X - Polynomial.C (1 : F) ∣ b l :=
        Polynomial.dvd_iff_isRoot.mpr (e l)
      choose d hd using div
      have pn := Polynomial.X_sub_C_ne_zero (1 : F)
      have dn : d j ≠ 0 := by intro z; exact ne (by rw [hd,z,mul_zero])
      rw [hd j,Polynomial.natDegree_mul pn dn,Polynomial.natDegree_X_sub_C] at deg
      apply ih (d j).natDegree (by omega) d rfl _ dn
      simp only [hd,mul_smul,← Finset.smul_sum] at eq
      exact (smul_eq_zero.mp eq).resolve_left pn
  simpa [Module.finrank_pi] using ip.fintype_card_le_finrank

theorem series_rank (v : I → Y → F) (P : I → J → PowerSeries F)
    (W : I → Y → Polynomial F) (special : ∀ i y, (W i y).eval 1 = v i y)
    (link : ∀ n (i : Fin n → I) (c : Fin n → PowerSeries F),
      (∑ j, c j • P (i j)) = 0 → ∀ y, (∑ j, c j * (W (i j) y : PowerSeries F)) = 0) :
    Module.Finite F (span F (Set.range v)) ∧
      finrank F (span F (Set.range v)) ≤ Fintype.card J := by
  apply selection_bound
  intro n a mem ind
  choose i hi using mem
  have iv : LinearIndependent F (fun j y => Polynomial.evalRingHom (1 : F) (W (i j) y)) := by
    change LinearIndependent F (fun j y => (W (i j) y).eval 1)
    simp only [special,hi]
    exact ind
  have iw := lift_independence _ (Polynomial.coeToPowerSeries.ringHom (R := F))
    (fun x h => by
      have z : x = 0 := Polynomial.coe_injective F (by simpa using h)
      rw [z,map_zero]) (fun j => W (i j)) iv
  have ip : LinearIndependent (PowerSeries F) (fun j => P (i j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    apply Fintype.linearIndependent_iff.mp iw c
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact link n i c eq y
  simpa [Module.finrank_pi] using ip.fintype_card_le_finrank

end
end Woca
