module
public import Woca.Simulate

@[expose] public section
namespace Woca.Counter
open Relation
abbrev Lang := List Letter → Prop
def joinLang (L M : Lang) : Lang := fun w => ∃ u v, w = u++v ∧ L u ∧ M v

inductive Loop (L : Lang) : Lang
  | stop : Loop L []
  | more {x y} (a : L x) (b : Loop L y) : Loop L (x++y)

def traces : Prog Letter → Lang
  | .skip => fun w => w = []
  | .atom a => fun w => w = [a]
  | .seq p q => joinLang (traces p) (traces q)
  | .alt p q => fun w => traces p w ∨ traces q w
  | .star p => Loop (traces p)

def follows : List Letter → Pair → Pair → Prop
  | [], s, t => t = s
  | a::w, s, t => ∃ u, duo a s u ∧ follows w u t

theorem follows_append (x y : List Letter) (s t : Pair) :
    follows (x++y) s t ↔ ∃ u, follows x s u ∧ follows y u t := by
  induction x generalizing s with
  | nil => simp [follows]
  | cons a x ih =>
    simp only [List.cons_append,follows,ih]
    grind

theorem loop_end {L : Lang} {w} (h : Loop L w) {z} (k : L z) : Loop L (w++z) := by
  induction h with
  | stop => simpa using Loop.more k Loop.stop
  | more e _ ih => rw [List.append_assoc]; exact .more e ih

theorem execution (p : Prog Letter) (s t : Pair) :
    Exec duo p s t ↔ ∃ w, traces p w ∧ follows w s t := by
  induction p generalizing s t with
  | skip => simp [Exec,traces,follows]
  | atom a => simp [Exec,traces,follows]
  | alt p q ip iq =>
    simp only [Exec,traces,ip,iq]
    grind
  | seq p q ip iq =>
    simp only [Exec,traces,ip,iq,joinLang]
    constructor
    · rintro ⟨u,⟨x,a,b⟩,y,c,d⟩
      exact ⟨x++y,⟨x,y,rfl,a,c⟩,(follows_append ..).mpr ⟨u,b,d⟩⟩
    rintro ⟨_,⟨x,y,rfl,a,c⟩,h⟩
    obtain ⟨u,b,d⟩ := (follows_append ..).mp h
    exact ⟨u,⟨x,a,b⟩,y,c,d⟩
  | star p ih =>
    rw [Exec,traces]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨[],.stop,rfl⟩
      | tail _ a b =>
        obtain ⟨x,g,k⟩ := b
        obtain ⟨y,m,n⟩ := (ih ..).mp a
        exact ⟨x++y,loop_end g m,(follows_append ..).mpr ⟨_,k,n⟩⟩
    rintro ⟨w,g,k⟩
    induction g generalizing s with
    | stop => rw [follows] at k; subst t; exact .refl
    | more a _ l =>
      obtain ⟨u,b,d⟩ := (follows_append ..).mp k
      exact .head ((ih ..).mpr ⟨_,a,b⟩) (l u d)

def deriv (a : Letter) (L : Lang) : Lang := fun w => L (a::w)

theorem join_deriv (L M : Lang) (a : Letter) (w : List Letter) :
    deriv a (joinLang L M) w ↔ joinLang (deriv a L) M w ∨ (L [] ∧ deriv a M w) := by
  constructor
  · rintro ⟨x,y,e,h,k⟩
    cases x with
    | nil => rw [List.nil_append] at e; subst y; exact Or.inr ⟨h,k⟩
    | cons b x =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact Or.inl ⟨x,y,rfl,h,k⟩
  rintro (⟨x,y,rfl,h,k⟩|⟨h,k⟩)
  · exact ⟨a::x,y,rfl,h,k⟩
  exact ⟨[],a::w,rfl,h,k⟩

theorem loop_deriv (L : Lang) (a : Letter) (w : List Letter) :
    deriv a (Loop L) w ↔ joinLang (deriv a L) (Loop L) w := by
  constructor
  · intro h
    change Loop L (a::w) at h
    generalize e : a::w = z at h
    induction h with
    | stop => contradiction
    | @more x y hx hy ih =>
      cases x with
      | nil => exact ih e
      | cons b x =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨x,y,rfl,hx,hy⟩
  rintro ⟨x,y,rfl,h,k⟩
  exact Loop.more (x := a::x) h k

end Woca.Counter
