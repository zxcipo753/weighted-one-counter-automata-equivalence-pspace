module
public import Woca.Loops

@[expose] public section
namespace Woca.Space.Process
variable {V : Type} [DecidableEq V] {m : ℕ}

def multiply (p q : Process (ZMod m)) :=
  p.bind fun x => q.map (x * ·)

/-- Each level of the stack stores a cursor, the sum so far, and
at most one returned factor. The two subcalls use the same space. -/
def power (e : Order V) (entry : V → V → Process (ZMod m)) :
    ℕ → ℕ → V → V → Process (ZMod m)
  | 0,t,i,j => if t = 0 then give (if i=j then 1 else 0) else entry i j
  | d+1,t,i,j => total e fun v =>
      multiply (power e entry d (t/2) i v) (power e entry d (t-t/2) v j)

theorem power_run [Fintype V] (e : Order V) (entry : V → V → Process (ZMod m))
    (T : Matrix V V ℤ) (h : ∀ i j, (entry i j).Returns (T i j : ZMod m)) (d t : ℕ) (i j : V) :
    (power e entry d t i j).Returns (Modular.residue T m d t i j) := by
  induction d generalizing t i j with
  | zero =>
    rw [power,Modular.residue]
    split
    · exact give_run _
    exact h i j
  | succ d ih =>
    rw [power,Modular.residue]
    apply total_run
    intro v
    exact bind_run (ih _ _ _) (map_run (ih _ _ _) _)

theorem power_space (e : Order V) (entry : V → V → Process (ZMod m))
    {a b c : ℕ} (index : Fits V a) (scalar : Fits (ZMod m) b)
    (h : ∀ i j, Fits (entry i j).State c) (d t : ℕ) (i j : V) :
    Fits (power e entry d t i j).State (c+d*(a+2*b+3)) := by
  induction d generalizing t i j with
  | zero =>
    rw [power]
    split
    · exact Fits.unit.mono (by omega)
    exact (h i j).mono (by omega)
  | succ d ih =>
    rw [power,Nat.succ_mul]
    let n := c+d*(a+2*b+3)
    have step (v : V) :
        Fits (multiply (power e entry d (t/2) i v)
          (power e entry d (t-t/2) v j)).State (b+n+1) :=
      bind_space (ih _ _ _) scalar (fun _ => ih _ _ _)
    unfold total
    exact (scan_space (z := (0 : ZMod m)) (op := (· + ·)) index scalar step).mono
      (by unfold n; omega)

end Woca.Space.Process
