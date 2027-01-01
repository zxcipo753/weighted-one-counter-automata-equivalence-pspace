module
public import Woca.Listed

@[expose] public section
namespace Woca.Counter.Serialization

/-- A solver may diverge off the promise, even on well-formed inputs. -/
def OnPromise (f : Table × Table → Part Bool) (c : ℕ) :=
  ∀ {S E R D : Type} [Fintype S] [Fintype E] [Fintype R] [Fintype D]
    (B : Acceptor Input S E) (C : Acceptor Input R D) (x y : Table),
    Lists B x → Lists C y → Bounded B c → Bounded C c →
    ∃ b, b ∈ f (x,y) ∧ (b = true ↔ B.language = C.language)

theorem no_partial_solver (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∃ f : Table × Table → Part Bool, Partrec f ∧ OnPromise f c := by
  rintro ⟨f,alg,h⟩
  obtain ⟨S,a,j,d,g,k⟩ := ambiguity_two c hc
  have part := alg.comp ((list_primitive d).pair (Primrec.const universalTable)).to_comp
  have ok (n : ℕ) := h _ _ _ _ (represents d n) universal_lists (g n).1 (g n).2
  choose r hr er using ok
  apply k
  exact ComputablePred.computable_iff.mpr
    ⟨r,part.of_eq_tot hr,funext fun n => propext (er n).symm⟩

def OnTreePromise (f : Table × Table → Part Bool) (c : ℕ) :=
  ∀ {S E R D : Type} [Fintype S] [Fintype E] [Fintype R] [Fintype D]
    (B : Acceptor Input S E) (C : Acceptor Input R D) (x y : Table),
    Lists B x → Lists C y → TreeBound B.reading c → TreeBound C.reading c →
    ∃ b, b ∈ f (x,y) ∧ (b = true ↔ B.reading.generated = C.reading.generated)

theorem no_partial_grammar_solver (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∃ f : Table × Table → Part Bool, Partrec f ∧ OnTreePromise f c := by
  rintro ⟨f,alg,h⟩
  apply no_partial_solver c hc
  refine ⟨f,alg,?_⟩
  intro S E R D _ _ _ _ B C x y u v b g
  simpa only [Acceptor.generated_reading] using h B C x y u v (tree_bound b) (tree_bound g)

end Woca.Counter.Serialization
