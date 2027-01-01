module
public import Woca.Residual
public import Woca.Subtract

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset Submodule Module
open scoped Classical
variable {A Q E F S D : Type*} [Field F] [Fintype E] [Fintype Q]
variable (B : Machine (Option A) Q E F)

theorem context_rank {L m : ℕ} (T : Short A L → Matrix Q Q (Bi F)) (good : B.FiniteSuccess) :
    let U := span F (Set.range fun d : RelationRow T m => d.measured B)
    finrank F (contexts B.silentValue U L) ≤ Fintype.card (Q × Q × Fin (m+1)) := by
  intro U
  let v := fun w : Short A L => ctx B.silentValue U w.val
  have e : contexts B.silentValue U L = span F (Set.range v) := by
    unfold contexts
    congr 1
    exact Set.image_eq_range _ _
  rw [e]
  suffices ∀ n (i : Fin n → Short A L) (c : Fin n → Polynomial F),
      (∑ j, c j • flatCol T m (i j)) = 0 → (∑ j, (c j).eval 1 • v (i j)) = 0 from
    (regular_rank v (flatCol T m) this).2
  intro n i c rel
  funext x
  let d : RelationRow T m := ⟨x,n,i,c,rel⟩
  have du : d.measured B ∈ U := subset_span ⟨d,rfl⟩
  have zero : U.mkQ (d.measured B) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr du
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,v,ctx,← map_smul,← map_sum]
  refine Eq.trans (congrArg U.mkQ ?_) zero
  funext y
  simp only [RelationRow.measured,RelationRow.total,RelationRow.word,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,B.specialize_total good,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d]

/-- The silent case of Lemma 4, with arbitrary block length. -/
theorem silent_quotient (good : B.FiniteSuccess) (L : ℕ) :
    let p := Fintype.card Q
    ∃ U : Submodule F (List A → F), Module.Finite F U ∧
      finrank F U ≤ p * (2*p*L+1) ∧
      finrank F (contexts B.silentValue U L) ≤ p^2 * (2*p*L+1) := by
  intro p
  choose T bd err using fun v : Short A L => B.padded L v.val v.property
  obtain ⟨finite,rank⟩ := RelationRow.residual_rank B good bd err
  refine ⟨_,finite,?_,?_⟩
  · simpa [p] using rank
  simpa [p,sq,Nat.mul_assoc] using B.context_rank (m := 2*p*L) T good

variable [Fintype S] [Fintype D] (C : Machine (Option A) S D F)

theorem silent_description [Finite A] [LinearOrder A] (b : B.FiniteSuccess) (c : C.FiniteSuccess)
    (ne : B.silentValue ≠ C.silentValue) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, First (B.silentValue - C.silentValue) w ∧
      ∃ u v, Description (block p p) w u v ∧ u ≤ budget p p ∧ v ≤ 3*budget p p := by
  intro p
  have pos : 1 ≤ p := by
    by_contra! bad
    have a : IsEmpty Q := Fintype.card_eq_zero_iff.mp (by unfold p at bad; omega)
    have d : IsEmpty S := Fintype.card_eq_zero_iff.mp (by unfold p at bad; omega)
    apply ne
    funext w
    rw [← B.evalSilent_correct b,← C.evalSilent_correct c]
    simp [evalSilent,boundedValue]
  obtain ⟨U,finite,hd,hr⟩ :=
    (B.difference C).silent_quotient (B.finite_difference C b c) (block p p)
  rw [silent_difference B C b c,Fintype.card_sum] at hr
  rw [Fintype.card_sum] at hd
  exact context_criterion U (show finrank F U ≤ height p p from hd)
    (hr.trans_lt (strict_threshold p p pos)) (sub_ne_zero.mpr ne)

end
end Woca.Machine
