module
public import Woca.Silent

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset
open scoped Classical
variable {A Q E F : Type*} [Field F]
variable (B : Machine (Option A) Q E F)

def Limited (x : Head Q) := ∀ w : List A, ∃ k : ℕ,
    ∀ es, B.Segment x es → B.spells es = w → es.length ≤ k

/-- Inserting a segment in a proper context adds at least one edge. -/
def Inside (x y : Head Q) (a b : List A) := ∀ es, B.Segment y es →
    ∃ fs, B.Segment x fs ∧ B.spells fs = a ++ B.spells es ++ b ∧ es.length < fs.length

variable {B} {x y z : Head Q} {a b : List A}

theorem Limited.child (h : B.Limited x) (g : B.Inside x y a b) : B.Limited y := by
  intro w
  obtain ⟨k,hk⟩ := h (a ++ w ++ b)
  refine ⟨k,fun es d e => ?_⟩
  obtain ⟨fs,s,u,v⟩ := g es d
  exact v.le.trans (hk fs s (by rw [u,e]))

theorem initial_limited (h : B.FiniteSuccess) {q : Q} (ok : B.init q ≠ 0) :
    B.Limited (false,q,none) := by
  intro w
  refine ⟨(h w).toFinset.sup (fun p => p.2.length),fun es d e => ?_⟩
  have hmem : (q,es) ∈ (h w).toFinset :=
    (h w).mem_toFinset.mpr ⟨e,mul_ne_zero ok ((B.accepted_iff es q).mpr d)⟩
  exact le_sup (f := fun p => p.2.length) hmem

theorem Inside.trans (h : B.Inside x y [] []) (g : B.Inside y z [] []) :
    B.Inside x z [] [] := by
  intro es d
  obtain ⟨fs,s,u,v⟩ := g es d
  obtain ⟨gs,t,i,j⟩ := h fs s
  exact ⟨gs,t,by simp [i,u],v.trans j⟩

theorem Limited.no_cycle (h : B.Limited x) {es} (d : B.Segment x es) :
    ¬ B.Inside x x [] [] := by
  intro g
  have grow (k : ℕ) : ∃ fs, B.Segment x fs ∧ B.spells fs = B.spells es ∧ k ≤ fs.length := by
    induction k with
    | zero => exact ⟨es,d,rfl,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨fs,s,u,v⟩ := ih
      obtain ⟨gs,t,i,j⟩ := g fs s
      exact ⟨gs,t,by simp [i,u],by omega⟩
  obtain ⟨k,hk⟩ := h (B.spells es)
  obtain ⟨fs,s,u,v⟩ := grow (k+1)
  exact Nat.not_succ_le_self _ (v.trans (hk fs s u))

variable [Fintype Q]

def lowerHeads (B : Machine (Option A) Q E F) (x : Head Q) :=
  univ.filter (fun z => z = x ∨ B.Inside x z [] [])

def level (B : Machine (Option A) Q E F) (x : Head Q) := (B.lowerHeads x).card

theorem level_pos (B : Machine (Option A) Q E F) (x : Head Q) : 0 < B.level x :=
  card_pos.mpr ⟨x,by simp [lowerHeads]⟩

theorem level_le (B : Machine (Option A) Q E F) (x : Head Q) :
    B.level x ≤ grammarSize (Fintype.card Q) := by
  apply (card_le_univ _).trans
  simp [Head,grammarSize]
  nlinarith

theorem Limited.less (h : B.Limited x) {es} (d : B.Segment x es)
    (g : B.Inside x y [] []) : B.level y < B.level x := by
  apply card_lt_card
  simp only [lowerHeads,ssubset_def,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · rintro z (rfl|k)
    · exact Or.inr g
    exact Or.inr (g.trans k)
  intro sub
  rcases sub (x := x) (Or.inl rfl) with e | k
  · subst y; exact h.no_cycle d g
  exact h.no_cycle d (g.trans k)

/-- If the yield has the same length, both sides of the context are empty. -/
theorem Limited.compare (h : B.Limited x) {es fs} (d : B.Segment x es)
    (g : B.Inside x y a b) (e : B.spells es = a ++ B.spells fs ++ b) :
    B.Limited y ∧ (B.spells fs).length ≤ (B.spells es).length ∧
    ((B.spells fs).length = (B.spells es).length → B.level y < B.level x) := by
  refine ⟨h.child g,by rw [e]; simp; omega,?_⟩
  rw [e,List.length_append,List.length_append]
  intro len
  have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
  have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
  subst a b
  exact h.less d g

end
end Woca.Machine
