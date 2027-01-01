module
public import Woca.Polynomial
public import Woca.Corollary

@[expose] public section
namespace Woca.Space
open Machine Finset

/-- The ordinary tabular interface uses the input indices in their given order. -/
def numbered (a q e : ℕ) : Tables (Fin a) (Fin q) (Fin e) :=
  ⟨Order.fin a,Order.fin q,Order.fin e⟩

def solve {a q e r f : ℕ} (B : Machine (Option (Fin a)) (Fin q) (Fin e) ℚ)
    (C : Machine (Option (Fin a)) (Fin r) (Fin f) ℚ) :=
  compare B C (numbered a q e) (numbered a r f)

/-- A single polynomial for all alphabet sizes, dimensions and weights,
and a single executable producer of the binary transition function. -/
theorem uniform_rational :
    ∃ P : Polynomial ℕ, ∀ {a q e r f : ℕ}
      (B : Machine (Option (Fin a)) (Fin q) (Fin e) ℚ)
      (C : Machine (Option (Fin a)) (Fin r) (Fin f) ℚ),
      B.FiniteSuccess → C.FiniteSuccess →
      registerBits (input (B.difference C)) ≤ P.eval (binarySize B + binarySize C) ∧
      (solve B C).Decides (B.silentValue = C.silentValue) := by
  obtain ⟨P,h⟩ := polynomial_space
  exact ⟨P,fun B C b c => ⟨h B C,rational_pspace B C _ _ b c⟩⟩

variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]

def tableSize (A Q E : Type) [Fintype A] [Fintype Q] [Fintype E] :=
  Fintype.card A + Fintype.card Q + 3 * Fintype.card (Slot Q E) + 1

omit [Fintype A] [Fintype Q] [Fintype E] in
theorem unit_slot (B : Acceptor (Option A) Q E) (i : Slot Q E) :
    B.unitWeight.original i = 0 ∨ B.unitWeight.original i = 1 := by
  rcases i with u|q|⟨q,b⟩|e <;> simp [original,Acceptor.unitWeight]

theorem unit_size (B : Acceptor (Option A) Q E) :
    binarySize B.unitWeight = tableSize A Q E := by
  have h (i : Slot Q E) : digits (B.unitWeight.original i).den +
      digits (B.unitWeight.original i).num.natAbs = 2 := by
    rcases unit_slot B i with h | h <;> rw [h] <;> decide
  simp only [binarySize,tableSize,h,sum_const,card_univ,smul_eq_mul]
  omega

theorem uniform_unambiguous :
    ∃ P : Polynomial ℕ, ∀ {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E]
      [Fintype S] [Fintype D] [LinearOrder A] [DecidableEq Q] [DecidableEq S]
      (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) S D)
      (t : Tables A Q E) (u : Tables A S D),
      registerBits (input (B.unitWeight.difference C.unitWeight)) ≤
          P.eval (tableSize A Q E + tableSize A S D) ∧
      (B.UniquePaths → C.UniquePaths →
        (compare B.unitWeight C.unitWeight t u).Decides (B.silentLanguage = C.silentLanguage)) ∧
      (B.UniqueTrees → C.UniqueTrees →
        (compare B.unitWeight C.unitWeight t u).Decides (B.generated = C.generated)) ∧
      (B.ZeroEnd → C.ZeroEnd → B.UniqueSupplied → C.UniqueSupplied →
        (compare B.unitWeight C.unitWeight t u).Decides (B.supplied = C.supplied)) := by
  obtain ⟨P,h⟩ := polynomial_space
  refine ⟨P,?_⟩
  intro A Q E S D _ _ _ _ _ _ _ _ B C t u
  exact ⟨by simpa only [unit_size] using h B.unitWeight C.unitWeight,
    B.silent_pspace C t u,B.grammar_pspace C t u,B.supplied_pspace C t u⟩

end Woca.Space
