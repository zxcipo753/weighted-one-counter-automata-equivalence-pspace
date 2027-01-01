module
public import Woca.Decide

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E F : Type*} [Field F]
variable (B : Machine (Option A) Q E F)

def spells (es : List E) := es.filterMap B.letter

omit [Field F] in
theorem spells_add (es fs : List E) :
    B.spells (es ++ fs) = B.spells es ++ B.spells fs := List.filterMap_append

omit [Field F] in
theorem spells_cons (e : E) (es : List E) :
    B.spells (e::es) = (B.letter e).toList ++ B.spells es := by
  simp only [spells,List.filterMap_cons]
  cases B.letter e <;> rfl

def legal (s : Bool) (q : Q) (e : E) : Prop :=
  B.src e = q ∧ B.test e = s ∧ (B.move e = .down → s = true) ∧ B.weight e ≠ 0

open scoped Classical
noncomputable section

/-- A fixed list of edge indices determines the path from its start.
Illegal paths and zero final choices contribute zero. -/
def walk : List E → Q → ℕ → F
  | [], q, n => B.final q (decide (0 < n))
  | e::es, q, n => if B.legal (decide (0<n)) q e then
        B.weight e * walk es (B.dst e) ((B.move e).next n) else 0

def mass (p : Q × List E) := B.init p.1 * B.walk p.2 p.1 0
def successes (w : List A) := {p : Q × List E | B.spells p.2 = w ∧ B.mass p ≠ 0}
def FiniteSuccess := ∀ w, (B.successes w).Finite

def silentValue (w : List A) := ∑ᶠ p ∈ B.successes w, B.mass p

theorem walk_cons_iff (e : E) (es : List E) (q : Q) (n : ℕ) :
    B.walk (e::es) q n ≠ 0 ↔ B.legal (decide (0<n)) q e ∧
      B.walk es (B.dst e) ((B.move e).next n) ≠ 0 := by
  rw [walk]
  by_cases he : B.legal (decide (0<n)) q e
  · simp [he,he.2.2.2]
  simp [he]

abbrev Head (Q : Type*) := Bool × Q × Option Q

/-- First descent grammar. At sign s a segment either finishes without
crossing the starting level, or exits by the very first descent below it. -/
inductive Segment : Head Q → List E → Prop
  | stop {s q} (ok : B.final q s ≠ 0) : Segment (s,q,none) []
  | drop {s q e} (ok : B.legal s q e) (m : B.move e = .down) :
      Segment (s,q,some (B.dst e)) [e]
  | flat {s q e t es} (ok : B.legal s q e) (m : B.move e = .stay)
      (child : Segment (s,B.dst e,t) es) : Segment (s,q,t) (e::es)
  | rise {s q e es} (ok : B.legal s q e) (m : B.move e = .up)
      (child : Segment (true,B.dst e,none) es) : Segment (s,q,none) (e::es)
  | join {s q e r t es fs} (ok : B.legal s q e) (m : B.move e = .up)
      (first : Segment (true,B.dst e,some r) es)
      (last : Segment (s,r,t) fs) : Segment (s,q,t) (e::(es ++ fs))

variable {B}

theorem Segment.sound {x : Head Q} {es : List E} (d : B.Segment x es) (n : ℕ)
    (sign : decide (0<n) = x.1) (fs : List E)
    (tail : match x.2.2 with
      | none => fs = []
      | some r => B.walk fs r (n-1) ≠ 0) :
    B.walk (es ++ fs) x.2.1 n ≠ 0 := by
  induction d generalizing n fs with
  | stop ok =>
    change fs = [] at tail
    subst fs
    simpa only [List.nil_append,walk,sign] using ok
  | drop ok m =>
    rw [List.singleton_append,walk_cons_iff]
    exact ⟨sign.symm ▸ ok,by rw [m]; exact tail⟩
  | flat ok m _ ih =>
    rw [List.cons_append,walk_cons_iff]
    exact ⟨sign.symm ▸ ok,by rw [m]; exact ih n sign fs tail⟩
  | rise ok m _ ih =>
    rw [List.cons_append,walk_cons_iff]
    exact ⟨sign.symm ▸ ok,by rw [m]; exact ih (n+1) (by simp) fs tail⟩
  | join ok m _ _ il ir =>
    rw [List.cons_append,List.append_assoc,walk_cons_iff]
    exact ⟨sign.symm ▸ ok,by rw [m]; exact il (n+1) (by simp) _ (ir n sign fs tail)⟩

theorem walk_split {q : Q} {n : ℕ} {es : List E} (h : B.walk es q n ≠ 0) :
    B.Segment (decide (0<n),q,none) es ∨
    (0 < n ∧ ∃ r us vs, es = us ++ vs ∧ B.Segment (true,q,some r) us ∧
      B.walk vs r (n-1) ≠ 0) := by
  cases es with
  | nil => exact Or.inl (.stop h)
  | cons e es =>
    obtain ⟨ok,rest⟩ := (B.walk_cons_iff ..).mp h
    cases m : B.move e with
    | down =>
      have pos := of_decide_eq_true (ok.2.2.1 m)
      rw [m] at rest
      rw [decide_eq_true pos] at ok
      exact Or.inr ⟨pos,_,[e],es,rfl,.drop ok m,rest⟩
    | stay =>
      rw [m,Move.next] at rest
      rcases walk_split rest with fin | ⟨pos,r,u,v,rfl,d,t⟩
      · exact Or.inl (.flat ok m fin)
      rw [decide_eq_true pos] at ok
      exact Or.inr ⟨pos,r,e::u,v,rfl,.flat ok m d,t⟩
    | up =>
      rw [m,Move.next] at rest
      rcases walk_split rest with fin | ⟨_,r,u,v,rfl,d,t⟩
      · exact Or.inl (.rise ok m (by simpa using fin))
      -- The suffix after the first descent is shorter than the entire path.
      simp only [Nat.add_sub_cancel] at t
      rcases walk_split t with fin | ⟨pos,a,l,z,rfl,c,k⟩
      · exact Or.inl (.join ok m d fin)
      rw [decide_eq_true pos] at ok
      exact Or.inr ⟨pos,a,e::(u++l),z,by simp,.join ok m d c,k⟩
termination_by es.length
decreasing_by all_goals (simp_all only [List.length_cons,List.length_append]; omega)

theorem accepted_iff (B : Machine (Option A) Q E F) (es : List E) (q : Q) :
    B.walk es q 0 ≠ 0 ↔ B.Segment (false,q,none) es := by
  constructor
  · intro h
    exact (walk_split h).resolve_right fun e => Nat.lt_irrefl _ e.1
  intro d
  simpa using d.sound 0 rfl [] rfl

end
end Woca.Machine
