module
public import Woca.Parse

@[expose] public section
namespace Woca.Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E)

abbrev Extended (Q E : Type) := E ⊕ Option (Q × Bool)

/-- A disabled final choice is encoded as an impossible zero-test decrement. -/
def drain : Acceptor (Option A) (Option Q) (Extended Q E) where
  src := Sum.elim (some ∘ B.src) (Option.map Prod.fst)
  dst := Sum.elim (some ∘ B.dst) (fun _ => none)
  test := Sum.elim B.test fun
    | none => true
    | some (q,s) => B.accepts q s && s
  move := Sum.elim B.move fun
    | none => .down
    | some (q,s) => if B.accepts q s then .stay else .down
  letter := Sum.elim B.letter fun _ => none
  initial := (Option.elim · false B.initial)
  accepts := fun q s => q.isNone && !s

theorem drained : B.drain.ZeroEnd := by intro q; simp [drain]

def pad : List E → Q → ℕ → List (Extended Q E)
  | [], q, n => .inr (some (q,decide (0<n))) :: List.replicate n (.inr none)
  | e::es, _, n => .inl e :: pad es (B.dst e) ((B.move e).next n)

def undo (fs : List (Extended Q E)) : List E := fs.filterMap Sum.getLeft?

theorem undo_pad (es : List E) (q : Q) (n : ℕ) : undo (B.pad es q n) = es := by
  induction es generalizing q n with
  | nil =>
    simp only [pad,undo,List.filterMap_cons,Sum.getLeft?]
    induction n <;> simp_all [List.replicate_succ,Sum.getLeft?]
  | cons e es ih => simp [pad,undo,Sum.getLeft?] at *; apply ih

theorem pad_labels (es : List E) (q : Q) (n : ℕ) :
    B.drain.unitWeight.spells (B.pad es q n) = B.unitWeight.spells es := by
  induction es generalizing q n with
  | nil =>
    rw [pad,Machine.spells_cons]
    change B.drain.unitWeight.spells (List.replicate n (.inr none)) = []
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,Machine.spells_cons]; exact ih
  | cons e es ih => rw [pad,Machine.spells_cons,Machine.spells_cons,ih]; rfl

theorem drain_loop (fs : List (Extended Q E)) (n : ℕ) :
    B.drain.unitWeight.walk fs none n ≠ 0 ↔ fs = List.replicate n (.inr none) := by
  induction n generalizing fs with
  | zero =>
    cases fs with
    | nil => simp [Machine.walk,unitWeight,drain]
    | cons f fs =>
      rw [Machine.walk_cons_iff]
      rcases f with e|(_|p) <;> simp [Machine.legal,unitWeight,drain]
  | succ n ih =>
    rw [List.replicate_succ]
    cases fs with
    | nil => simp [Machine.walk,unitWeight,drain]
    | cons f fs =>
      rw [Machine.walk_cons_iff]
      rcases f with e|(_|p)
      · simp [Machine.legal,unitWeight,drain]
      · change _ ∧ B.drain.unitWeight.walk fs none n ≠ 0 ↔ _
        rw [ih]
        simp [Machine.legal,unitWeight,drain]
      simp [Machine.legal,unitWeight,drain]

theorem terminal_ok (q r : Q) (n : ℕ) (s : Bool) :
    B.drain.unitWeight.legal (decide (0<n)) (some q) (.inr (some (r,s))) ↔
      r=q ∧ s=decide (0<n) ∧ B.accepts r s = true := by
  cases h : B.accepts r s <;> cases s <;> simp [Machine.legal,unitWeight,drain,h]

theorem drain_walk (fs : List (Extended Q E)) (q : Q) (n : ℕ) :
    B.drain.unitWeight.walk fs (some q) n ≠ 0 ↔
      B.unitWeight.walk (undo fs) q n ≠ 0 ∧ B.pad (undo fs) q n = fs := by
  induction fs generalizing q n with
  | nil => simp [Machine.walk,unitWeight,drain,undo,pad]
  | cons f fs ih =>
    rw [Machine.walk_cons_iff]
    rcases f with e|(_|⟨r,s⟩)
    · have eq : B.drain.unitWeight.legal (decide (0<n)) (some q) (.inl e) ↔
          B.unitWeight.legal (decide (0<n)) q e := by simp [Machine.legal,unitWeight,drain]
      rw [eq]
      change _ ∧ B.drain.unitWeight.walk fs (some (B.dst e)) ((B.move e).next n) ≠ 0 ↔
        B.unitWeight.walk (e::undo fs) q n ≠ 0 ∧ B.pad (e::undo fs) q n = _
      rw [ih,Machine.walk_cons_iff,pad,List.cons.injEq]
      tauto
    · simp [Machine.legal,unitWeight,drain,undo,List.filterMap_cons,Sum.getLeft?]
      cases fs.filterMap Sum.getLeft? <;> simp [pad]
    rw [terminal_ok]
    constructor
    · rintro ⟨⟨rfl,rfl,a⟩,h⟩
      have m : B.drain.unitWeight.move (.inr (some (r,decide (0<n)))) = .stay := by
        simp [unitWeight,drain,a]
      rw [m] at h
      have eq := (B.drain_loop fs n).mp h
      subst fs
      rw [show Sum.inr (some (r,decide (0<n))) :: List.replicate n (.inr none) = B.pad [] r n from rfl,
        undo_pad]
      exact ⟨by simp [Machine.walk,unitWeight,a],rfl⟩
    rintro ⟨h,k⟩
    generalize undo (_::_) = es at h k
    cases es with
    | cons => simp [pad] at k
    | nil =>
      simp only [pad,List.cons.injEq,Sum.inr.injEq,Option.some.injEq,Prod.mk.injEq] at k
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := k
      have a : B.accepts q (decide (0<n)) = true := by simpa [Machine.walk,unitWeight] using h
      have m : B.drain.unitWeight.move (.inr (some (q,decide (0<n)))) = .stay := by
        simp [unitWeight,drain,a]
      rw [m]
      exact ⟨⟨rfl,rfl,a⟩,(B.drain_loop _ n).mpr rfl⟩

end Woca.Acceptor
