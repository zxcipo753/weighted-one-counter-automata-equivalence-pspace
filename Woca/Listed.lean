module
public import Woca.Serialization

@[expose] public section
namespace Woca.Counter.Serialization
open Primrec
variable {Q : Type} [Fintype Q] [DecidableEq Q] (d : Control Q)

omit [DecidableEq Q] in
theorem name_primitive (i : Bool) (q : Q) {k : ℕ × ℕ → ℕ} (h : Primrec k) :
    Primrec (fun x => (i,some (number q,k x))) :=
  (Primrec.const i).pair (option_some.comp ((Primrec.const _).pair h))

theorem emit_primitive (i : Bool) (q : Q) (b : Bool) (a : Input) :
    Primrec₂ (emit d i q b a) := by
  have zero : PrimrecPred (fun x : ℕ × ℕ => x.2=0) :=
    Primrec.eq.comp snd (Primrec.const 0)
  have first : Primrec (fun x : ℕ × ℕ => decide (q=d.start ∧ x.2=x.1)) :=
    by
      by_cases h : q=d.start
      · simp only [h,true_and]
        exact (Primrec.eq.comp snd fst).decide
      simp only [h,false_and,decide_false]
      exact Primrec.const _
  have final : Primrec (fun x : ℕ × ℕ => !(decide (x.2=0) && d.accept q)) := by
    refine (Primrec.ite zero (Primrec.const (!d.accept q)) (Primrec.const true)).of_eq ?_
    intro x
    by_cases h : x.2=0 <;> simp [h]
  have go {t : ℕ × ℕ → Name} (h : Primrec t) (m : ℕ) :
      Primrec (fun x : ℕ × ℕ =>
        ((i,some (number q,x.2)),decide (q=d.start ∧ x.2=x.1),
         !(decide (x.2=0) && d.accept q),b,number a,t x,m)) :=
    (name_primitive i q snd).pair (first.pair (final.pair ((Primrec.const b).pair
      ((Primrec.const (number a)).pair (h.pair (Primrec.const m))))))
  apply Primrec₂.mk
  cases a with
  | none =>
    exact Primrec.ite zero (go (Primrec.const (i,none)) 1)
      (go (name_primitive i q (nat_sub.comp snd (Primrec.const 1))) (if i then 1 else 2))
  | some a =>
    exact Primrec.ite (zero.and (Primrec.eq.comp (Primrec.const (legalFor a i b)) (Primrec.const true)))
      (go (name_primitive i (d.next q a) snd) (displacement (localMove a i)))
      (go (Primrec.const (i,none)) 1)

theorem rows_primitive (x : Index Q) : Primrec (fun n => rows d n x) := by
  rcases x with ⟨i,_|q,b,a⟩
  · exact Primrec.const _
  exact Primrec.list_map (Primrec.list_range.comp Primrec.succ) (emit_primitive d i q b a)

theorem list_primitive : Primrec (listing d) := by
  have aux (l : List (Index Q)) : Primrec (fun n => l.flatMap (rows d n)) := by
    induction l with
    | nil => exact Primrec.const _
    | cons x l ih =>
      simp only [List.flatMap_cons]
      exact Primrec.list_append.comp (rows_primitive d x) ih
  exact aux _

/-- The input is an ordinary pair of finite transition tables. The predicate
may answer arbitrarily on malformed tables and outside the ambiguity promise. -/
def Solves (P : Table × Table → Prop) (c : ℕ) :=
  ∀ {S E R D : Type} [Fintype S] [Fintype E] [Fintype R] [Fintype D]
    (B : Acceptor Input S E) (C : Acceptor Input R D) (x y : Table),
    Lists B x → Lists C y → Bounded B c → Bounded C c → (P (x,y) ↔ B.language = C.language)

theorem listed_undecidable (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∃ P : Table × Table → Prop, ComputablePred P ∧ Solves P c := by
  rintro ⟨P,alg,h⟩
  obtain ⟨S,f,j,d,g,k⟩ := ambiguity_two c hc
  apply k
  apply (pullback alg ((list_primitive d).pair (Primrec.const universalTable))).of_eq
  intro n
  exact h _ _ _ _ (represents d n) universal_lists (g n).1 (g n).2

def SolvesTrees (P : Table × Table → Prop) (c : ℕ) :=
  ∀ {S E R D : Type} [Fintype S] [Fintype E] [Fintype R] [Fintype D]
    (B : Acceptor Input S E) (C : Acceptor Input R D) (x y : Table),
    Lists B x → Lists C y → TreeBound B.reading c → TreeBound C.reading c →
    (P (x,y) ↔ B.reading.generated = C.reading.generated)

theorem listed_grammar_undecidable (c : ℕ) (hc : 2 ≤ c) :
    ¬ ∃ P : Table × Table → Prop, ComputablePred P ∧ SolvesTrees P c := by
  rintro ⟨P,alg,h⟩
  apply listed_undecidable c hc
  refine ⟨P,alg,?_⟩
  intro S E R D _ _ _ _ B C x y u v b g
  simpa only [Acceptor.generated_reading] using h B C x y u v (tree_bound b) (tree_bound g)

end Woca.Counter.Serialization
