module
public import Woca.TraceLanguage

@[expose] public section
namespace Woca.Counter

def Covered (S : Set Lang) (L : Lang) := ∀ w, L w → ∃ M ∈ S, M w ∧ ∀ v, M v → L v
def Stable (S : Set Lang) := ∀ M ∈ S, ∀ a, Covered S (deriv a M)
def Regular (L : Lang) := ∃ S : Set Lang, S.Finite ∧ Stable S ∧ Covered S L

variable {L M : Lang} {S T : Set Lang}

theorem Covered.mono (h : Covered S L) (sub : S ⊆ T) : Covered T L := by
  intro w e
  obtain ⟨m,g,a,b⟩ := h w e
  exact ⟨m,sub g,a,b⟩

theorem Covered.step (h : Covered S L) (st : Stable S) (a : Letter) : Covered S (deriv a L) := by
  intro w e
  obtain ⟨m,g,b,c⟩ := h (a::w) e
  obtain ⟨n,i,j,k⟩ := st m g a w b
  exact ⟨n,i,j,fun v hv => c _ (k v hv)⟩

theorem Covered.join (h : Covered S L) (M : Lang) :
    Covered ((fun l => joinLang l M) '' S) (joinLang L M) := by
  rintro _ ⟨x,y,rfl,a,b⟩
  obtain ⟨m,g,u,v⟩ := h x a
  refine ⟨joinLang m M,⟨_,g,rfl⟩,⟨x,y,rfl,u,b⟩,?_⟩
  rintro _ ⟨x,y,rfl,k,l⟩
  exact ⟨x,y,rfl,v x k,l⟩

theorem Regular.alt (l : Regular L) (r : Regular M) : Regular (fun w => L w ∨ M w) := by
  obtain ⟨S,s,p,u⟩ := l
  obtain ⟨T,t,q,v⟩ := r
  refine ⟨S ∪ T,s.union t,?_,?_⟩
  · rintro m (h|h) a
    · exact (p _ h a).mono Set.subset_union_left
    exact (q _ h a).mono Set.subset_union_right
  rintro w (a|a)
  · obtain ⟨m,h,x,y⟩ := u w a
    exact ⟨m,Or.inl h,x,fun _ b => Or.inl (y _ b)⟩
  obtain ⟨m,h,x,y⟩ := v w a
  exact ⟨m,Or.inr h,x,fun _ b => Or.inr (y _ b)⟩

theorem Regular.join (l : Regular L) (r : Regular M) : Regular (joinLang L M) := by
  obtain ⟨S,s,p,u⟩ := l
  obtain ⟨T,t,q,v⟩ := r
  refine ⟨_,(s.image (fun l => joinLang l M)).union t,?_,(u.join M).mono Set.subset_union_left⟩
  rintro m (⟨i,h,rfl⟩|h) a
  · intro w e
    rcases (join_deriv ..).mp e with k|⟨k,z⟩
    · obtain ⟨j,b,x,y⟩ := (p i h a).join M w k
      exact ⟨j,Or.inl b,x,fun _ c => (join_deriv ..).mpr (Or.inl (y _ c))⟩
    obtain ⟨j,b,x,y⟩ := v.step q a w z
    exact ⟨j,Or.inr b,x,fun _ c => (join_deriv ..).mpr (Or.inr ⟨k,y _ c⟩)⟩
  exact (q _ h a).mono Set.subset_union_right

theorem Regular.loop (l : Regular L) : Regular (Loop L) := by
  obtain ⟨S,s,p,u⟩ := l
  let T := (fun i => joinLang i (Loop L)) '' S
  have core (a) : Covered (insert (Loop L) T) (deriv a (Loop L)) := by
    rw [show deriv a (Loop L) = joinLang (deriv a L) (Loop L) from
      funext fun w => propext (loop_deriv L a w)]
    exact ((u.step p a).join _).mono (Set.subset_insert _ _)
  refine ⟨insert (Loop L) T,(s.image _).insert _,?_,fun w h => ⟨_,Set.mem_insert _ _,h,fun _ => id⟩⟩
  rintro m (rfl|⟨i,h,rfl⟩) a
  · exact core a
  intro w e
  rcases (join_deriv ..).mp e with k|⟨k,z⟩
  · obtain ⟨j,b,x,y⟩ := (p i h a).join (Loop L) w k
    exact ⟨j,Or.inr b,x,fun _ c => (join_deriv ..).mpr (Or.inl (y _ c))⟩
  obtain ⟨j,b,x,y⟩ := core a w z
  exact ⟨j,b,x,fun _ c => (join_deriv ..).mpr (Or.inr ⟨k,y _ c⟩)⟩

theorem finite_control (p : Prog Letter) : Regular (traces p) := by
  induction p with
  | skip =>
    refine ⟨{traces .skip},Set.finite_singleton _,?_,fun w h =>
      ⟨_,rfl,h,fun _ => id⟩⟩
    rintro _ rfl a w h
    simp [deriv,traces] at h
  | atom a =>
    refine ⟨{traces (.atom a),traces .skip},(Set.finite_singleton _).insert _,?_,fun w h =>
      ⟨_,Or.inl rfl,h,fun _ => id⟩⟩
    rintro _ (rfl|rfl) b w h
    · simp [deriv,traces] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨traces .skip,Or.inr rfl,rfl,fun v e => by simp_all [deriv,traces]⟩
    simp [deriv,traces] at h
  | seq _ _ l r => exact l.join r
  | alt _ _ l r => exact l.alt r
  | star _ l => exact l.loop

structure Control (Q : Type) where
  start : Q
  next : Q → Letter → Q
  accept : Q → Bool

def Control.check {Q} (d : Control Q) (q : Q) (w : List Letter) :=
  d.accept (w.foldl d.next q)

theorem controller (p : Prog Letter) :
    ∃ (Q : Type) (_ : Fintype Q) (d : Control Q), ∀ w, d.check d.start w = true ↔ traces p w := by
  classical
  obtain ⟨S,s,h,u⟩ := finite_control p
  let Q := {L : Lang // Covered S L}
  let : Fintype S := s.fintype
  let map : Q → Set S := fun l => {m | ∀ w, m.val w → l.val w}
  have inj : Function.Injective map := by
    intro l m e
    apply Subtype.ext
    funext w
    apply propext
    have sub (l m : Q) (e : map l = map m) (k : l.val w) : m.val w := by
      obtain ⟨a,b,c,d⟩ := l.property w k
      have v : (⟨a,b⟩ : S) ∈ map m := e ▸ (show (⟨a,b⟩ : S) ∈ map l from d)
      exact v _ c
    exact ⟨sub _ _ e,sub _ _ e.symm⟩
  let q : Control Q := ⟨⟨_,u⟩,fun l a => ⟨_,l.property.step h a⟩,fun l => decide (l.val [])⟩
  have ok (w) (l : Q) : q.check l w = true ↔ l.val w := by
    induction w generalizing l with
    | nil => change decide (l.val []) = true ↔ _; simp
    | cons a w ih => exact ih (q.next l a)
  exact ⟨Q,Fintype.ofInjective _ inj,q,fun w => ok w _⟩

end Woca.Counter
