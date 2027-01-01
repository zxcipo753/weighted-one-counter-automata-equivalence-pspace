module
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Woca.Counter
open Relation

/-- Finite control by regular expressions over primitive instructions. -/
inductive Prog (I : Type)
  | skip
  | atom (i : I)
  | seq (p q : Prog I)
  | alt (p q : Prog I)
  | star (p : Prog I)

infixr:62 " ;;ₚ " => Prog.seq
variable {I J S T : Type}

def Exec (δ : I → S → S → Prop) : Prog I → S → S → Prop
  | .skip, s, t => t = s
  | .atom i, s, t => δ i s t
  | .seq p q, s, t => ∃ u, Exec δ p s u ∧ Exec δ q u t
  | .alt p q, s, t => Exec δ p s t ∨ Exec δ q s t
  | .star p, s, t => ReflTransGen (Exec δ p) s t

def expand (f : I → Prog J) : Prog I → Prog J
  | .skip => .skip
  | .atom i => f i
  | .seq p q => .seq (expand f p) (expand f q)
  | .alt p q => .alt (expand f p) (expand f q)
  | .star p => .star (expand f p)

theorem simulate {δ : I → S → S → Prop} {ε : J → T → T → Prop}
    (f : I → Prog J) (enc : S → T) (valid : S → Prop)
    (atom : ∀ i s, valid s → ∀ t, Exec ε (f i) (enc s) t ↔
      ∃ u, δ i s u ∧ valid u ∧ t = enc u)
    (closed : ∀ i s u, valid s → δ i s u → valid u)
    (p : Prog I) (s : S) (hs : valid s) (t : T) :
    Exec ε (expand f p) (enc s) t ↔ ∃ u, Exec δ p s u ∧ valid u ∧ t = enc u := by
  have keep (p : Prog I) {a b} (h : valid a) (e : Exec δ p a b) : valid b := by
    induction p generalizing a b with
    | skip => rw [Exec] at e; exact e.symm ▸ h
    | atom i => exact closed i _ _ h e
    | seq p q l r =>
      rw [Exec] at e
      obtain ⟨u,m,n⟩ := e
      exact r (l h m) n
    | alt p q l r => rw [Exec] at e; exact e.elim (l h) (r h)
    | star p k =>
      rw [Exec] at e
      induction e with
      | refl => exact h
      | tail _ a ih => exact k ih a
  induction p generalizing s t with
  | skip => simp [Exec,expand,hs]
  | atom i => exact atom i s hs t
  | seq p q hp hq =>
    rw [expand,Exec]
    constructor
    · rintro ⟨a,b,c⟩
      obtain ⟨u,g,h,rfl⟩ := (hp _ hs _).mp b
      obtain ⟨v,k,l,e⟩ := (hq _ h _).mp c
      exact ⟨v,by rw [Exec]; exact ⟨u,g,k⟩,l,e⟩
    rintro ⟨v,e,k,rfl⟩
    rw [Exec] at e
    obtain ⟨u,g,h⟩ := e
    have hu := keep p hs g
    exact ⟨_,(hp _ hs _).mpr ⟨u,g,hu,rfl⟩,(hq _ hu _).mpr ⟨v,h,k,rfl⟩⟩
  | alt p q hp hq =>
    rw [expand,Exec]
    constructor
    · rintro (e|e)
      · obtain ⟨u,h,g,r⟩ := (hp s hs t).mp e
        exact ⟨u,by rw [Exec]; exact Or.inl h,g,r⟩
      obtain ⟨u,h,g,r⟩ := (hq s hs t).mp e
      exact ⟨u,by rw [Exec]; exact Or.inr h,g,r⟩
    rintro ⟨u,h,g,r⟩
    rw [Exec] at h
    exact h.elim (fun a => Or.inl ((hp _ hs _).mpr ⟨u,a,g,r⟩))
      (fun b => Or.inr ((hq _ hs _).mpr ⟨u,b,g,r⟩))
  | star p hp =>
    rw [expand,Exec]
    simp only [Exec]
    constructor
    · intro path
      induction path with
      | refl => exact ⟨s,.refl,hs,rfl⟩
      | tail _ step ih =>
        obtain ⟨u,a,h,rfl⟩ := ih
        obtain ⟨v,b,k,e⟩ := (hp _ h _).mp step
        exact ⟨v,a.tail b,k,e⟩
    rintro ⟨v,path,hv,rfl⟩
    clear hv
    induction path with
    | refl => exact .refl
    | @tail b c path step ih =>
      have hu : valid b := keep (.star p) hs (by rw [Exec]; exact path)
      exact ih.tail ((hp _ hu _).mpr ⟨_,step,keep p hu step,rfl⟩)

/-- A deterministic terminating fragment has exactly one possible exit. -/
def Done (δ : I → S → S → Prop) (p : Prog I) (s t : S) := ∀ u, Exec δ p s u ↔ u = t
variable {δ : I → S → S → Prop} {p q : Prog I} {s t u : S}

theorem Done.seq (h : Done δ p s t) (k : Done δ q t u) : Done δ (p ;;ₚ q) s u := by
  intro v
  rw [Exec]
  simp only [h _,exists_eq_left,k v]

theorem Done.refl (s : S) : Done δ .skip s s := fun _ => by rw [Exec]

theorem Done.stop (off : ∀ t, ¬ Exec δ p s t) (last : Done δ q s u) :
    Done δ (.star p ;;ₚ q) s u := by
  intro v
  simp only [Exec]
  constructor
  · rintro ⟨a,b,c⟩
    rcases ReflTransGen.cases_head b with e | ⟨x,h,_⟩
    · subst a; exact (last _).mp c
    exact (off x h).elim
  exact fun e => ⟨_,.refl,(last _).mpr e⟩

theorem Done.more (off : ∀ v, ¬ Exec δ q s v) (first : Done δ p s t)
    (rest : Done δ (.star p ;;ₚ q) t u) : Done δ (.star p ;;ₚ q) s u := by
  intro v
  specialize rest v
  simp only [Exec] at rest ⊢
  constructor
  · rintro ⟨a,b,c⟩
    rcases ReflTransGen.cases_head b with e | ⟨x,h,k⟩
    · subst a; exact (off _ c).elim
    rw [(first _).mp h] at k
    exact rest.mp ⟨a,k,c⟩
  intro e
  obtain ⟨a,b,c⟩ := rest.mpr e
  exact ⟨a,.head ((first t).mpr rfl) b,c⟩

end Woca.Counter
