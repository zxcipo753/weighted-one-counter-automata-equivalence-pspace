module
public import Woca.Decision
public import Woca.Threshold

@[expose] public section
namespace Woca.Acceptor
open Space
variable {A Q E S D : Type}

def supplied (B : Acceptor (Option A) Q E) (w : List A) := (B.trees w).Nonempty
def UniqueSupplied (B : Acceptor (Option A) Q E) := ∀ w, (B.trees w).Subsingleton

theorem supplied_eq {B : Acceptor (Option A) Q E} (z : B.ZeroEnd) :
    B.supplied = B.silentLanguage := by
  funext w
  exact propext (Set.nonempty_coe_sort.symm.trans
    ((B.treeEquiv z w).nonempty_congr.trans Set.nonempty_coe_sort))

theorem supplied_unique {B : Acceptor (Option A) Q E} (z : B.ZeroEnd) :
    B.UniqueSupplied ↔ B.UniquePaths := by
  apply forall_congr'
  intro w
  rw [← Set.subsingleton_coe,← Set.subsingleton_coe]
  exact (B.treeEquiv z w).subsingleton_congr

variable [Fintype A] [LinearOrder A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]
    (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) S D)

theorem supplied_witness (z : B.ZeroEnd) (y : C.ZeroEnd)
    (h : B.UniqueSupplied) (g : C.UniqueSupplied) (ne : B.supplied ≠ C.supplied) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, ¬ (B.supplied w ↔ C.supplied w) ∧ w.length ≤ cutoff p p ∧
      (∀ v, key v < key w → (B.supplied v ↔ C.supplied v)) ∧
      ∃ r c, Description (block p p) w r c ∧ r ≤ budget p p ∧ c ≤ 3*budget p p := by
  rw [supplied_eq z,supplied_eq y] at ne ⊢
  exact B.silent_witness C ((supplied_unique z).mp h) ((supplied_unique y).mp g) ne

variable [DecidableEq Q] [DecidableEq S] (t : Tables A Q E) (u : Tables A S D)

theorem silent_pspace (b : B.UniquePaths) (c : C.UniquePaths) :
    (Space.compare B.unitWeight C.unitWeight t u).Decides (B.silentLanguage = C.silentLanguage) :=
  Binary.transfer (rational_pspace _ _ t u (B.finite_unique b) (C.finite_unique c))
    (B.language_eq C b c)

theorem grammar_pspace (b : B.UniqueTrees) (c : C.UniqueTrees) :
    (Space.compare B.unitWeight C.unitWeight t u).Decides (B.generated = C.generated) := by
  rw [generated_eq,generated_eq]
  exact B.silent_pspace C t u (B.unique_iff.mp b) (C.unique_iff.mp c)

theorem supplied_pspace (z : B.ZeroEnd) (y : C.ZeroEnd)
    (b : B.UniqueSupplied) (c : C.UniqueSupplied) :
    (Space.compare B.unitWeight C.unitWeight t u).Decides (B.supplied = C.supplied) := by
  rw [supplied_eq z,supplied_eq y]
  exact B.silent_pspace C t u ((supplied_unique z).mp b) ((supplied_unique y).mp c)

variable (M : Acceptor A Q E) (N : Acceptor A S D)

theorem realtime_pspace (b : M.Unambiguous) (c : N.Unambiguous) :
    (Space.compare M.reading.unitWeight N.reading.unitWeight t u).Decides
      (M.language = N.language) := by
  rw [← M.generated_reading,← N.generated_reading]
  exact M.reading.grammar_pspace N.reading t u (M.unique_reading.mpr b) (N.unique_reading.mpr c)

theorem realtime_grammar_pspace (b : M.reading.UniqueTrees) (c : N.reading.UniqueTrees) :
    (Space.compare M.reading.unitWeight N.reading.unitWeight t u).Decides
      (M.reading.generated = N.reading.generated) :=
  M.reading.grammar_pspace N.reading t u b c

end Woca.Acceptor
