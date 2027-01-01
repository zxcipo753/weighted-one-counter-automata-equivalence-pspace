module
public import Woca.Undecidable
public import Woca.Embedding

@[expose] public section
namespace Woca
namespace Acceptor
variable {A Q E R D : Type} [Fintype Q] [Fintype E] [Fintype R] [Fintype D]
  [Fintype A] [LinearOrder A]

theorem grammar_witness (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) R D)
    (h : B.UniqueTrees) (g : C.UniqueTrees) (ne : B.generated ≠ C.generated) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, ¬ (B.generated w ↔ C.generated w) ∧ w.length ≤ cutoff p p ∧
      (∀ v, key v < key w → (B.generated v ↔ C.generated v)) ∧
      ∃ r c, Description (block p p) w r c ∧ r ≤ budget p p ∧ c ≤ 3*budget p p := by
  rw [generated_eq,generated_eq] at ne ⊢
  exact B.silent_witness C (B.unique_iff.mp h) (C.unique_iff.mp g) ne

theorem grammar_realtime_witness (B : Acceptor A Q E) (C : Acceptor A R D)
    (h : B.reading.UniqueTrees) (g : C.reading.UniqueTrees)
    (ne : B.reading.generated ≠ C.reading.generated) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, ¬ (B.reading.generated w ↔ C.reading.generated w) ∧ w.length ≤ cutoff p 1 ∧
      (∀ v, key v < key w → (B.reading.generated v ↔ C.reading.generated v)) ∧
      ∃ r c, Description (block p 1) w r c ∧ r ≤ budget p 1 ∧ c ≤ 3*budget p 1 := by
  rw [generated_reading,generated_reading] at ne ⊢
  exact B.witness C (B.unique_reading.mp h) (C.unique_reading.mp g) ne

end Acceptor

namespace Counter
variable {A Q E : Type}

def TreeBound (B : Acceptor (Option A) Q E) (c : ℕ) :=
  ∀ w, Finite (B.parses w) ∧ Nat.card (B.parses w) ≤ c

theorem tree_bound [Fintype Q] [Fintype E] {B : Acceptor A Q E} {c : ℕ}
    (h : Bounded B c) : TreeBound B.reading c := by
  intro w
  let := (h w).1
  exact ⟨Finite.of_equiv _ (B.realtimeTrees w).symm,
    (Nat.card_congr (B.realtimeTrees w)).trans_le (h w).2⟩

theorem grammar_ambiguity_two (c : ℕ) (hc : 2 ≤ c) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (d : Control S),
      (∀ n, TreeBound (historyUnion d n).reading c ∧ TreeBound (universal Input).reading c) ∧
      ¬ ComputablePred (fun n =>
        (historyUnion d n).reading.generated = (universal Input).reading.generated) := by
  obtain ⟨S,f,j,d,h,k⟩ := ambiguity_two c hc
  refine ⟨S,f,j,d,fun n => ⟨tree_bound (h n).1,tree_bound (h n).2⟩,?_⟩
  simpa only [Acceptor.generated_reading] using k

end Counter
end Woca
