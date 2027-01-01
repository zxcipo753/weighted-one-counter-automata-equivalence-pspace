module
public import Woca.Grammar

@[expose] public section
namespace Woca
open Finset

namespace Machine
variable {A Q E F : Type} (B : Machine A Q E F)

def reading : Machine (Option A) Q E F := { B with letter := some ∘ B.letter }

variable [Field F] [Fintype E] [Fintype Q]

theorem reading_finite : B.reading.FiniteSuccess := by
  intro w
  apply ((univ (α := Q) ×ˢ listsThrough E w.length).finite_toSet).subset
  intro p h
  apply mem_product.mpr
  refine ⟨mem_univ _,(mem_listsThrough ..).mpr ?_⟩
  rw [← h.1]
  have e : B.reading.spells p.2 = p.2.map B.letter := by
    simp [spells,reading,List.filterMap_eq_map]
  rw [e,List.length_map]

omit [Fintype Q] in
theorem reading_run [DecidableEq A] [DecidableEq Q] (t : ℕ) (w : List A) (q : Q) (n : ℕ)
    (h : w.length ≤ t) : B.reading.bounded t w q n = B.run w B.finish q n := by
  induction t generalizing w q n with
  | zero =>
    have : w = [] := by simpa using h
    subst w; simp [bounded,stopValue,run,reading,finish]
  | succ t ih =>
    cases w with
    | nil => simp [bounded,stopValue,consume,reading,run,finish]
    | cons a w =>
      rw [bounded,run_cons,sum_filter,show B.reading.stopValue (a::w) q n = 0 by simp [stopValue],
        zero_add]
      refine sum_congr rfl fun e _ => ?_
      have eq : B.reading.fires q n e ∧ B.reading.consume (a::w) e ↔ B.enabled a q n e := by
        simp [fires,consume,reading,enabled]; grind
      simp only [show B.reading.letter e = some (B.letter e) from rfl,
        Option.toList_some,List.length_singleton,List.drop_succ_cons,List.drop_zero,
        ih w _ _ (by simpa using h)]
      split_ifs <;> first | rfl | tauto

theorem reading_value : B.reading.silentValue = B.value := by
  classical
  funext w
  let t := max w.length (fuel (Fintype.card Q) w.length)
  rw [← B.reading.bounded_correct B.reading_finite w le_rfl le_rfl (le_max_right w.length _),
    boundedValue,value,start_sum]
  exact sum_congr rfl fun q _ => congrArg (B.init q * ·) (B.reading_run t w q 0 (le_max_left ..))

end Machine

namespace Acceptor
variable {A Q E : Type} (B : Acceptor A Q E)

def reading : Acceptor (Option A) Q E := { B with letter := some ∘ B.letter }

variable [Fintype E] [Fintype Q]

noncomputable def readingEquiv (w : List A) : B.reading.unitWeight.successes w ≃ B.Paths w := by
  have f : B.reading.unitWeight.FiniteSuccess := B.unitWeight.reading_finite
  let := (f w).fintype
  let := B.pathsType w
  apply Fintype.equivOfCardEq
  have eq : B.reading.unitWeight.silentValue w = B.unitWeight.value w :=
    congrFun B.unitWeight.reading_value w
  rw [count _ f,path_count,Set.Finite.card_toFinset,Nat.card_eq_fintype_card] at eq
  exact_mod_cast eq

noncomputable def realtimeTrees (w : List A) : B.reading.parses w ≃ B.Paths w :=
  (B.reading.correspondence w).trans (B.readingEquiv w)

theorem generated_reading : B.reading.generated = B.language := by
  funext w
  exact propext (Set.nonempty_coe_sort.symm.trans (B.realtimeTrees w).nonempty_congr)

theorem unique_reading : B.reading.UniqueTrees ↔ B.Unambiguous := by
  apply forall_congr'
  intro w
  exact (Set.subsingleton_coe _).symm.trans (B.realtimeTrees w).subsingleton_congr

end Acceptor
end Woca
