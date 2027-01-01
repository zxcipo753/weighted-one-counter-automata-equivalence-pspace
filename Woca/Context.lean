module
public import Woca.Words
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Woca
open Finset Submodule Module
noncomputable section
variable {F A : Type*} [Field F]

theorem ordered_independent {ι M K : Type*} [AddCommGroup M] [Module F M]
    [LinearOrder K] (key : ι → K) (inj : Function.Injective key) (v : ι → M)
    (fresh : ∀ i, v i ∉ span F (v '' {j | key j < key i})) :
    LinearIndependent F v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g eq j hj
  by_contra ne
  obtain ⟨i,hi,top⟩ := (s.filter fun k => g k ≠ 0).exists_max_image key
    ⟨j,mem_filter.mpr ⟨hj,ne⟩⟩
  obtain ⟨hi,gi⟩ := mem_filter.mp hi
  apply fresh i
  rw [← smul_mem_iff _ gi]
  rw [← add_sum_erase _ _ hi] at eq
  rw [eq_neg_of_add_eq_zero_left eq]
  apply neg_mem
  apply Submodule.sum_mem
  intro k hk
  by_cases hk0 : g k = 0
  · simp [hk0]
  apply smul_mem
  obtain ⟨ne',hk⟩ := mem_erase.mp hk
  exact subset_span ⟨k,lt_of_le_of_ne (top _ (mem_filter.mpr ⟨hk,hk0⟩))
    (fun e => ne' (inj e)),rfl⟩

theorem within_rank {ι M : Type*} [AddCommGroup M] [Module F M]
    (s : Finset ι) (V : Submodule F M) [Module.Finite F V]
    (v : s → M) (inside : ∀ i, v i ∈ V) (ind : LinearIndependent F v) :
    s.card ≤ finrank F V := by
  let f : s → V := fun i => ⟨v i,inside i⟩
  have hf : LinearIndependent F f := LinearIndependent.of_comp V.subtype ind
  simpa using hf.fintype_card_le_finrank

theorem bounded_words [Finite A] (L : ℕ) : {w : List A | w.length ≤ L}.Finite := by
  apply ((Set.finite_Iic L).biUnion (t := fun n => Set.range (@List.ofFn A n))
    (fun _ _ => Set.finite_range _)).subset
  intro w hw
  exact Set.mem_biUnion hw ⟨w.get,List.ofFn_get w⟩

def ctx (f : List A → F) (U : Submodule F (List A → F)) (v x : List A) :
    (List A → F) ⧸ U := U.mkQ (fun y => f (x ++ v ++ y))

def contexts (f : List A → F) (U : Submodule F (List A → F)) (L : ℕ) :=
  span F (ctx f U '' {v | v.length ≤ L})

instance contexts_finite [Finite A] (f : List A → F) (U : Submodule F (List A → F)) (L : ℕ) :
    Module.Finite F (contexts f U L) :=
  Module.Finite.span_of_finite _ ((bounded_words L).image _)

variable [LinearOrder A]

def key (v : List A) : ℕ ×ₗ List A := toLex (v.length,v)

theorem earlier {a b : List A} : key a < key b ↔ List.Shortlex (· < ·) a b := by
  rw [key,key,Prod.Lex.toLex_lt_toLex,List.shortlex_def]
  exact or_congr Iff.rfl (and_congr Iff.rfl (List.lt_iff_lex_lt a b))

def First (f : List A → F) (w : List A) :=
  f w ≠ 0 ∧ ∀ v, key v < key w → f v = 0

theorem first_exists [Finite A] {f : List A → F} (nz : f ≠ 0) : ∃ w, First f w := by
  let s := {w | f w ≠ 0}
  have ne : s.Nonempty := by
    by_contra h
    exact nz (funext fun w => by_contra fun hw => h ⟨w,hw⟩)
  have wf := List.Shortlex.wf (Finite.wellFounded_of_trans_of_irrefl (α := A) (· < ·))
  refine ⟨wf.min s ne,wf.min_mem s ne,fun v hv => ?_⟩
  by_contra h
  exact wf.not_lt_min s h (earlier.mp hv)

theorem concat_lt {a b : List A} (x y : List A) (h : key a < key b) :
    key (x ++ a ++ y) < key (x ++ b ++ y) := by
  rw [List.append_assoc,List.append_assoc]
  apply earlier.mpr
  apply List.Shortlex.append_left
  rcases List.shortlex_def.mp (earlier.mp h) with h|⟨len,lex⟩
  · exact .of_length_lt (by simp [h])
  apply List.Shortlex.of_lex (by simp [len])
  clear h
  induction lex with
  | nil => simp at len
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using len))

def pivot {M : Type*} [AddCommGroup M] [Module F M] (v : List A → M) (a : List A) :=
  v a ∉ span F (v '' {b | key b < key a})

theorem sparse_layer [Finite A] {M : Type*} [AddCommGroup M] [Module F M]
    (v : List A → M) (V : Submodule F M) [Module.Finite F V] (L : ℕ)
    (hv : ∀ a, List.length a ≤ L → v a ∈ V)
    (low : finrank F V < L*(L+1)/2) :
    ∃ t, 0 < t ∧ t ≤ L ∧ ∃ S : Finset (List A), S.card ≤ t ∧
      ∀ a, List.length a = t → pivot (F := F) v a → a ∈ S := by
  classical
  let s := (bounded_words (A := A) L).toFinset.filter (pivot (F := F) v)
  have hs : ∀ a, a ∈ s ↔ a.length ≤ L ∧ pivot (F := F) v a := by
    intro a
    simp [s]
  have rank : s.card ≤ finrank F V := by
    apply within_rank s V (fun a => v a) (fun a => hv a ((hs a).mp a.property).1)
    apply ordered_independent (fun a => key a.val)
    · intro a b eq
      exact Subtype.ext (congrArg (fun x => (ofLex x).2) eq)
    intro a ha
    apply ((hs a).mp a.property).2
    exact span_mono (by rintro _ ⟨b,hb,rfl⟩; exact ⟨b.val,hb,rfl⟩) ha
  let d := fun i => s.filter fun a => a.length = i
  have dis : (↑(range (L+1)) : Set ℕ).PairwiseDisjoint d := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have sub : (range (L+1)).biUnion d ⊆ s := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hi).1
  by_contra h
  have ge : ∑ i ∈ range (L+1), i ≤ ∑ i ∈ range (L+1), (d i).card := by
    apply sum_le_sum
    intro i hi
    by_cases iz : i = 0
    · simp [iz]
    have il : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
    by_contra! sm
    exact h ⟨i,by omega,il,d i,sm.le,fun a len ha =>
      mem_filter.mpr ⟨(hs a).mpr ⟨len.le.trans il,ha⟩,len⟩⟩
  rw [sum_range_id, Nat.add_sub_cancel, Nat.mul_comm, ← card_biUnion dis] at ge
  exact (not_le.mpr low) (ge.trans ((card_le_card sub).trans rank))


theorem residual {f : List A → F} {U : Submodule F (List A → F)}
    {w x a y : List A} (first : First f w) (cut : x ++ a ++ y = w)
    (dep : ¬ pivot (F := F) (ctx f U) a) :
    ∃ r ∈ U, r y ≠ 0 ∧ ∀ z : List A, z.length < y.length → r z = 0 := by
  have dep' : ctx f U a ∈ span F (ctx f U '' {b | key b < key a}) := not_not.mp dep
  have lift : ∃ g, U.mkQ g = ctx f U a x ∧ g y = 0 ∧
      ∀ z : List A, z.length < y.length → g z = 0 := by
    generalize he : ctx f U a = v at dep' ⊢
    clear he
    induction dep' using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨b,hb,rfl⟩ := hb
      change key b < key a at hb
      refine ⟨fun z => f (x ++ b ++ z),rfl,first.2 _ (cut ▸ concat_lt x y hb),?_⟩
      intro z hz
      apply first.2
      apply earlier.mpr
      apply List.Shortlex.of_length_lt
      rw [← cut]
      simp only [List.length_append]
      have := List.shortlex_def.mp (earlier.mp hb)
      omega
    | zero => exact ⟨0,map_zero _,rfl,fun _ _ => rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨g,hg,eg,zg⟩ := hu
      obtain ⟨j,hj,ej,zj⟩ := hv
      exact ⟨g+j,by rw [map_add,hg,hj,Pi.add_apply],by simp [eg,ej],fun z hz => by simp [zg z hz,zj z hz]⟩
    | smul b v _ hv =>
      obtain ⟨g,hg,eg,zg⟩ := hv
      exact ⟨b • g,by rw [map_smul,hg,Pi.smul_apply],by simp [eg],fun z hz => by simp [zg z hz]⟩
  obtain ⟨g,hg,eg,zg⟩ := lift
  refine ⟨(fun z => f (x ++ a ++ z)) - g,(Submodule.Quotient.eq U).mp hg.symm,?_,?_⟩
  · rw [Pi.sub_apply, eg, sub_zero]
    exact cut.symm ▸ first.1
  intro z hz
  rw [Pi.sub_apply, zg z hz, sub_zero]
  apply first.2
  apply earlier.mpr
  apply List.Shortlex.of_length_lt
  rw [← cut]
  simp only [List.length_append]
  omega

theorem exception_bound {f : List A → F} {w : List A}
    (U : Submodule F (List A → F)) [Module.Finite F U] (first : First f w)
    (t : ℕ) (S : Finset (List A))
    (all : ∀ a, List.length a = t → pivot (F := F) (ctx f U) a → a ∈ S) :
    (bad w t S).card ≤ finrank F U := by
  let I := ↥(bad w t S)
  let y := fun i : I => w.drop (i.val+t)
  have len : ∀ i : I, i.val+t ≤ w.length := fun i => (mem_bad.mp i.property).1
  have row : ∀ i : I, ∃ r ∈ U, r (y i) ≠ 0 ∧ ∀ z : List A, z.length < (y i).length → r z = 0 := by
    intro i
    apply residual (a := window w t i.val) (x := w.take i.val) first
    · simp only [window,y,← List.take_add,List.take_append_drop]
    intro hp
    exact (mem_bad.mp i.property).2 (all _ (by
      simp only [window,List.length_take,List.length_drop]
      have := len i
      omega) hp)
  choose r mem diag upper using row
  apply within_rank _ U r mem
  apply ordered_independent (fun i : I => i.val) Subtype.val_injective
  intro i hi
  apply diag i
  generalize he : r i = v at hi ⊢
  clear he
  induction hi using Submodule.span_induction with
  | mem _ hj =>
    obtain ⟨j,hj,rfl⟩ := hj
    change j.val < i.val at hj
    apply upper
    simp only [y,List.length_drop]
    have := len i
    omega
  | zero => rfl
  | add _ _ _ _ hu hv => simp [hu,hv]
  | smul _ _ _ hv => simp [hv]

/-- Lemma 3. Finite dimensionality is explicit to avoid the infinite-rank
default value of natural-valued finrank. -/
theorem context_criterion [Finite A] {f : List A → F} {L H : ℕ}
    (U : Submodule F (List A → F)) [Module.Finite F U]
    (dim : finrank F U ≤ H) (low : finrank F (contexts f U L) < L*(L+1)/2)
    (nz : f ≠ 0) :
    ∃ w, First f w ∧ ∃ p c, Description L w p c ∧ p ≤ (H+1)*L ∧ c ≤ 3*((H+1)*L) := by
  obtain ⟨w,first⟩ := first_exists nz
  obtain ⟨t,ht,hl,S,hS,all⟩ := sparse_layer (ctx f U) (contexts f U L) L
    (fun a ha => subset_span ⟨a,ha,rfl⟩) low
  exact ⟨w,first,split_bad t S hS ht hl w H ((exception_bound U first t S all).trans dim)⟩

end
end Woca
