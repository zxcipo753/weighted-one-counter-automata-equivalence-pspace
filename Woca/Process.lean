module
public import Woca.RegistersSpace

@[expose] public section
namespace Woca.Space

/-- One deterministic transition either returns an answer or replaces
the writable registers. Inputs are read-only parameters. -/
structure Process (X : Type) where
  State : Type
  start : State
  step : State → X ⊕ State

namespace Process
variable {X Y Z : Type}

inductive Run (p : Process X) : p.State → X → Prop
  | done {s x} (h : p.step s = .inl x) : Run p s x
  | next {s t x} (h : p.step s = .inr t) (r : Run p t x) : Run p s x

def Returns (p : Process X) := p.Run p.start

theorem unique {p : Process X} {s : p.State} {x y : X} (h : p.Run s x) (k : p.Run s y) :
    x = y := by
  induction h with
  | done e => cases k <;> grind
  | next e _ ih => cases k <;> grind

def give (x : X) : Process X := ⟨Unit,(),fun _ => .inl x⟩

theorem give_run (x : X) : (give x).Returns x := .done rfl

def map (p : Process X) (f : X → Y) : Process Y :=
  ⟨p.State,p.start,fun s => Sum.map f id (p.step s)⟩

theorem map_run {p : Process X} {x : X} (h : p.Returns x) (f : X → Y) :
    (p.map f).Returns (f x) := by
  suffices ∀ (s : p.State) z, p.Run s z → (p.map f).Run s (f z) from this _ _ h
  intro s z r
  induction r with
  | done e => exact .done (by simp [map,e])
  | next e _ ih => exact .next (by simp [map,e]) ih

/-- Only the answer from the first computation survives in the second. -/
def bind (p : Process X) (q : X → Process Y) : Process Y where
  State := p.State ⊕ Σ x, (q x).State
  start := .inl p.start
  step
    | .inl s => match p.step s with
      | .inl x => .inr (.inr ⟨x,(q x).start⟩)
      | .inr t => .inr (.inl t)
    | .inr ⟨x,s⟩ => match (q x).step s with
      | .inl y => .inl y
      | .inr t => .inr (.inr ⟨x,t⟩)

theorem bind_run {p : Process X} {q : X → Process Y} {x : X} {y : Y}
    (h : p.Returns x) (k : (q x).Returns y) : (p.bind q).Returns y := by
  have right (a) (s : (q a).State) (b) (r : (q a).Run s b) :
      (p.bind q).Run (Sum.inr ⟨a,s⟩) b := by
    induction r with
    | done e => exact .done (by simp [bind,e])
    | next e _ ih => exact .next (by simp [bind,e]) ih
  suffices ∀ (s : p.State) a, p.Run s a → (q a).Returns y →
      (p.bind q).Run (Sum.inl s) y from this _ _ h k
  intro s a r
  induction r with
  | done e => intro t; exact .next (by simp [bind,e]) (right _ _ _ t)
  | next e _ ih => intro t; exact .next (by simp [bind,e]) (ih t)

theorem bind_space {p : Process X} {q : X → Process Y} {a b : ℕ}
    (h : Fits p.State a) (x : Fits X b) (k : ∀ i, Fits (q i).State a) :
    Fits (p.bind q).State (b+a+1) :=
  Fits.sum (h.mono (Nat.le_add_left ..)) (x.sigma k)

/-- A cursor in the table, an accumulator, and at most one active child. -/
def scan (e : Order X) (body : X → Process Y) (z : Z) (op : Z → Y → Z) : Process Z where
  State := (Fin (e.count+1) × Z) ⊕ Σ i : Fin e.count, Z × (body (e.atIndex i)).State
  start := .inl (0,z)
  step
    | .inl (j,a) =>
      if h : j.val < e.count then
        let i : Fin e.count := ⟨j.val,h⟩
        .inr (.inr ⟨i,a,(body (e.atIndex i)).start⟩)
      else .inl a
    | .inr ⟨i,a,s⟩ =>
      match (body (e.atIndex i)).step s with
      | .inl y => .inr (.inl (i.succ,op a y))
      | .inr t => .inr (.inr ⟨i,a,t⟩)

theorem scan_space {e : Order X} {body : X → Process Y} {z : Z} {op : Z → Y → Z} {a b c : ℕ}
    (index : Fits X a) (acc : Fits Z b) (child : ∀ x, Fits (body x).State c) :
    Fits (scan e body z op).State (a+b+c+2) := by
  have h := index.count e
  have i : Fits (Fin (e.count+1)) (a+1) := Fits.fin (by rw [pow_succ]; have := Nat.two_pow_pos a; omega)
  have g : Fits (Fin e.count) a := Fits.fin h
  refine Fits.sum ((i.pair acc).mono (by omega)) ?_
  exact (g.sigma (T := fun j => Z × (body (e.atIndex j)).State)
    (fun j => acc.pair (child _))).mono (by omega)

theorem scan_run {e : Order X} {body : X → Process Y} {z : Z} {op : Z → Y → Z}
    (inv : ℕ → Z → Prop) (init : inv 0 z)
    (keep : ∀ i : Fin e.count, ∀ a, inv i.val a →
      ∃ y, (body (e.atIndex i)).Returns y ∧ inv (i.val+1) (op a y)) :
    ∃ v, (scan e body z op).Returns v ∧ inv e.count v := by
  let p := scan e body z op
  have resume (i : Fin e.count) (a : Z) (s : (body (e.atIndex i)).State) (y : Y)
      (r : (body (e.atIndex i)).Run s y) (v : Z)
      (tail : p.Run (Sum.inl (i.succ,op a y)) v) : p.Run (Sum.inr ⟨i,a,s⟩) v := by
    induction r with
    | done h => exact .next (by simp [p,scan,h]) tail
    | next h _ ih => exact .next (by simp [p,scan,h]) (ih tail)
  suffices ∀ n (j : Fin (e.count+1)), j.val + n = e.count → ∀ a, inv j.val a →
      ∃ v, p.Run (Sum.inl (j,a)) v ∧ inv e.count v from this e.count 0 (by simp) z init
  intro n
  induction n with
  | zero =>
    intro j h a g
    have eq : j.val = e.count := by omega
    exact ⟨a,.done (by simp [p,scan,eq]),eq ▸ g⟩
  | succ n ih =>
    intro j h a g
    have lt : j.val < e.count := by omega
    let i : Fin e.count := ⟨j.val,lt⟩
    obtain ⟨y,r,k⟩ := keep i a g
    obtain ⟨v,t,b⟩ := ih i.succ (by simp [i]; omega) _ k
    exact ⟨v,.next (by simp [p,scan,lt,i]) (resume i a _ y r v t),b⟩

end Process
end Woca.Space
