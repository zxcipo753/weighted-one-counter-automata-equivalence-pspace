module
public import Woca.Agreement
public import Woca.Ambiguity

@[expose] public section
namespace Woca
namespace Machine
open Gap
variable {A Q E F S D : Type*} [Field F] [Fintype A] [LinearOrder A]
    [Fintype Q] [Fintype S] [Fintype E] [Fintype D]
variable (B : Machine (Option A) Q E F) (C : Machine (Option A) S D F)

/-- Full first-witness bound under the per-word finite-success promise. -/
theorem silent_bound (b : B.FiniteSuccess) (c : C.FiniteSuccess) (ne : B.silentValue ≠ C.silentValue) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, First (B.silentValue - C.silentValue) w ∧ w.length ≤ cutoff p p ∧
      ∃ u v, Description (block p p) w u v ∧ u ≤ budget p p ∧ v ≤ 3*budget p p := by
  classical
  intro p
  obtain ⟨w,hw,u,v,d,hu,hv⟩ := B.silent_description C b c ne
  obtain ⟨a,β,Z,h,g⟩ := (B.difference C).silent_presentation (B.finite_difference C b c)
  rw [B.silent_difference C b c] at g
  have size : Fintype.card (Vars (Q ⊕ S)) = grammarSize p := by rw [vars_size,Fintype.card_sum]
  exact ⟨w,hw,described_bound h _ g p p size hw d hu hv,u,v,d,hu,hv⟩

variable [DecidableEq Q] [DecidableEq S] [DecidableEq F]

def silentEquivalent : Bool :=
  let p := Fintype.card Q + Fintype.card S
  decide (∀ n : Fin (cutoff p p+1), ∀ w : Fin n.val → A,
    B.evalSilent (List.ofFn w) = C.evalSilent (List.ofFn w))

theorem silentEquivalent_correct (b : B.FiniteSuccess) (c : C.FiniteSuccess) :
    B.silentEquivalent C = true ↔ B.silentValue = C.silentValue := by
  simp only [silentEquivalent,decide_eq_true_eq,B.evalSilent_correct b,C.evalSilent_correct c]
  constructor
  · intro all
    by_contra ne
    obtain ⟨w,first,len,_⟩ := B.silent_bound C b c ne
    have h := all ⟨w.length,Nat.lt_succ_of_le len⟩ w.get
    rw [List.ofFn_get] at h
    exact first.1 (sub_eq_zero.mpr h)
  intro h n w
  rw [h]

end Machine

namespace Acceptor
open Finset
variable {A Q E S D : Type} (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) S D)

def silentLanguage (w : List A) := (B.unitWeight.successes w).Nonempty
def UniquePaths := ∀ w, (B.unitWeight.successes w).Subsingleton

theorem unit_walk (es : List E) (q : Q) (n : ℕ) :
    B.unitWeight.walk es q n ≠ 0 → B.unitWeight.walk es q n = 1 := by
  induction es generalizing q n with
  | nil => simp [Machine.walk,unitWeight]
  | cons e es ih =>
    rw [Machine.walk]
    split
    · rw [show B.unitWeight.weight e = 1 from rfl,one_mul]
      exact ih _ _
    simp

theorem unit_mass (p : Q × List E) : B.unitWeight.mass p ≠ 0 → B.unitWeight.mass p = 1 := by
  intro ne
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
  rw [Machine.mass,B.unit_walk _ _ _ b,mul_one]
  simpa [unitWeight] using a

theorem finite_unique (h : B.UniquePaths) : B.unitWeight.FiniteSuccess :=
  fun w => (h w).finite

theorem count (h : B.unitWeight.FiniteSuccess) (w : List A) :
    B.unitWeight.silentValue w = ((h w).toFinset.card : ℚ) := by
  rw [Machine.silentValue,finsum_mem_eq_finite_toFinset_sum _ (h w)]
  calc
    _ = ∑ _ ∈ (h w).toFinset, (1 : ℚ) := sum_congr rfl fun p hp =>
      B.unit_mass p ((h w).mem_toFinset.mp hp).2
    _ = _ := by simp

open scoped Classical in
theorem silent_indicator (h : B.UniquePaths) (w : List A) :
    B.unitWeight.silentValue w = if B.silentLanguage w then 1 else 0 := by
  have f := B.finite_unique h w
  rw [B.count (B.finite_unique h)]
  split
  · rename_i hw
    obtain ⟨p,hp⟩ := hw
    have s : f.toFinset = {p} := by
      ext q
      rw [Set.Finite.mem_toFinset,mem_singleton]
      exact ⟨fun k => h w k hp,by rintro rfl; exact hp⟩
    rw [s]; simp
  rename_i hw
  have s : f.toFinset = ∅ := eq_empty_of_forall_notMem fun p hp => hw ⟨p,f.mem_toFinset.mp hp⟩
  rw [s]; simp

theorem same_language (h : B.UniquePaths) (g : C.UniquePaths) (w : List A) :
    B.unitWeight.silentValue w = C.unitWeight.silentValue w ↔ (B.silentLanguage w ↔ C.silentLanguage w) := by
  rw [B.silent_indicator h,C.silent_indicator g]
  by_cases hb : B.silentLanguage w <;> by_cases hc : C.silentLanguage w <;> simp [hb,hc]

theorem language_eq (h : B.UniquePaths) (g : C.UniquePaths) :
    B.unitWeight.silentValue = C.unitWeight.silentValue ↔ B.silentLanguage = C.silentLanguage := by
  simp only [funext_iff,B.same_language C h g,eq_iff_iff]

variable [Fintype A] [LinearOrder A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]

theorem silent_witness (h : B.UniquePaths) (g : C.UniquePaths) (ne : B.silentLanguage ≠ C.silentLanguage) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, ¬ (B.silentLanguage w ↔ C.silentLanguage w) ∧ w.length ≤ cutoff p p ∧
      (∀ v, key v < key w → (B.silentLanguage v ↔ C.silentLanguage v)) ∧
      ∃ r c, Description (block p p) w r c ∧ r ≤ budget p p ∧ c ≤ 3*budget p p := by
  intro p
  obtain ⟨w,hw,bd,d⟩ := B.unitWeight.silent_bound C.unitWeight (B.finite_unique h)
    (C.finite_unique g) (mt (B.language_eq C h g).mp ne)
  refine ⟨w,fun e => hw.1 (sub_eq_zero.mpr ((B.same_language C h g w).mpr e)),bd,?_,d⟩
  exact fun v hv => (B.same_language C h g v).mp (sub_eq_zero.mp (hw.2 v hv))

theorem silent_decision [DecidableEq Q] [DecidableEq S] (h : B.UniquePaths) (g : C.UniquePaths) :
    B.unitWeight.silentEquivalent C.unitWeight = true ↔ B.silentLanguage = C.silentLanguage := by
  rw [Machine.silentEquivalent_correct _ _ (B.finite_unique h) (C.finite_unique g),B.language_eq C h g]

end Acceptor
end Woca
