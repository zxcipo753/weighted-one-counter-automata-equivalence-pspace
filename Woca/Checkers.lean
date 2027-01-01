module
public import Woca.Deterministic

@[expose] public section
namespace Woca.Counter

def allowed : Op → Bool → Bool
  | .inc, _ => true
  | .dec, s => s
  | .zero, s => !s

def motion : Op → Move
  | .inc => .up
  | .dec => .down
  | .zero => .stay

def legalFor (a : Letter) (i s : Bool) : Bool := if i = a.1 then allowed a.2 s else true
def localMove (a : Letter) (i : Bool) := if i = a.1 then motion a.2 else Move.stay
def shifted (a : Letter) (h : Pair) : Pair := fun i => (localMove a i).next (h i)

theorem sync (a : Letter) (h t : Pair) :
    duo a h t ↔ (∀ i, legalFor a i (decide (0<h i)) = true) ∧ t = shifted a h := by
  rw [pair_ext a.1 t (shifted a h)]
  rcases a with ⟨b,o⟩
  have e : (∀ i, legalFor (b,o) i (decide (0<h i)) = true) ↔
      allowed o (decide (0<h b)) = true := by
    constructor
    · intro f; simpa [legalFor] using f b
    intro f i
    by_cases u : i = b
    · subst i; simpa [legalFor] using f
    simp [legalFor,u]
  rw [e]
  cases o <;> simp [duo,acts,allowed,shifted,localMove,motion,Move.next] <;> omega

abbrev Input := Option Letter
abbrev State (Q : Type) (n : ℕ) := Option (Q × Fin (n+1))
variable {Q : Type} (d : Control Q) (n : ℕ)

def nextState (i : Bool) (s : State Q n) (b : Bool) (u : Input) : State Q n × Move :=
  Option.casesOn s (none,.stay) fun qk =>
    Option.casesOn u
      (if qk.2.val = 0 then (none,.stay)
       else (some (qk.1,⟨qk.2.val-1,Nat.lt_of_le_of_lt (Nat.sub_le qk.2.val 1) qk.2.isLt⟩),
             if i then .stay else .up))
      fun a =>
        if qk.2.val = 0 ∧ legalFor a i b then (some (d.next qk.1 a,qk.2),localMove a i)
        else (none,.stay)

def checker (i : Bool) : Device Input (State Q n) where
  start := some (d.start,⟨n,Nat.lt_succ_self n⟩)
  step := nextState d n i
  final u := match u with
    | none => false
    | some (q,k) => decide (k.val = 0) && d.accept q
  safe := by
    rintro (_|⟨q,k⟩) (_|⟨b,o⟩) <;> simp [nextState]
    · split <;> cases i <;> simp
    split
    · rename_i h
      by_cases e : i = b
      · subst i; cases o <;> simp_all [legalFor,allowed,localMove,motion]
      simp [localMove,e]
    simp

theorem sink (i : Bool) (w : List Input) (h) : (checker d n i).run w none h = false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

def joint (w : List Input) (q : Q) (k : Fin (n+1)) (h : Pair) :=
  ∀ i, (checker d n i).run w (some (q,k)) (h i) = true

theorem joint_step (a : Letter) (w : List Input) (q : Q) (h : Pair) :
    joint d n (some a::w) q 0 h ↔
      ∃ t, duo a h t ∧ joint d n w (d.next q a) 0 t := by
  simp only [sync,and_assoc,exists_eq_left,exists_and_left]
  constructor
  · intro u
    have good (i) : legalFor a i (decide (0<h i)) = true := by
      by_contra ne
      have g := u i
      rw [Device.run] at g
      simp only [checker,nextState,ne,and_false,ite_false] at g
      exact Bool.false_ne_true ((sink d n i w (h i)).symm.trans g)
    refine ⟨good,fun i => ?_⟩
    have g := u i
    rw [Device.run] at g
    simp only [checker,nextState,good i,Fin.val_zero,true_and,ite_true] at g
    exact g
  rintro ⟨g,t⟩ i
  rw [Device.run]
  simp only [checker,nextState,g i,Fin.val_zero,true_and,ite_true]
  exact t i

theorem joint_trace (w : List Input) (q : Q) (h : Pair) :
    joint d n w q 0 h ↔
      ∃ u, w = u.map some ∧ d.check q u = true ∧ ∃ t, follows u h t := by
  induction w generalizing q h with
  | nil =>
    simp [joint,checker,Device.run,Control.check,follows]
  | cons a w ih =>
    cases a with
    | none =>
      constructor
      · intro e
        have a := e false
        rw [Device.run] at a
        simp only [checker,nextState,Fin.val_zero,ite_true] at a
        exact (Bool.false_ne_true ((sink d n false w (h false)).symm.trans a)).elim
      rintro ⟨_|⟨a,u⟩,e,_⟩ <;> simp at e
    | some a =>
      rw [joint_step]
      constructor
      · rintro ⟨s,g,t⟩
        obtain ⟨u,e,k,v,l⟩ := (ih _ _).mp t
        exact ⟨a::u,by simp [e],k,v,by rw [follows]; exact ⟨s,g,l⟩⟩
      rintro ⟨u,e,k,v,l⟩
      cases u with
      | nil => contradiction
      | cons b u =>
        simp at e
        obtain ⟨rfl,rfl⟩ := e
        rw [follows] at l
        obtain ⟨s,g,t⟩ := l
        exact ⟨s,g,(ih _ _).mpr ⟨u,rfl,k,v,t⟩⟩

end Woca.Counter
