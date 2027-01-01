module
public import Woca.Proper

@[expose] public section
namespace Woca.Machine
open Gap PowerSeries Finset
noncomputable section
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A]
variable (B : Machine A Q E F)

/-- Six step tables (down at zero is empty), two tables for a matched
push/first-descent pair, and two tables of continuations. `none` denotes
finishing above the barrier; `some r` means exiting to r below it. -/
abbrev Vars (Q : Type*) [Fintype Q] :=
  (Bool × Fin 3 × Q × Q) ⊕ (Bool × Q × Q) ⊕ (Bool × Q × Option Q) ⊕
    Fin ((Fintype.card Q)^2 + 20*Fintype.card Q + 11)

theorem vars_size : Fintype.card (Vars Q) = grammarSize (Fintype.card Q) := by
  simp [Vars,grammarSize]; ring

def code : Move → Fin 3
  | .down => 0 | .stay => 1 | .up => 2

def st (s : Bool) (m : Move) (q r : Q) : Vars Q := .inl (s,code m,q,r)
def pair (s : Bool) (q r : Q) : Vars Q := .inr (.inl (s,q,r))
def varH (s : Bool) (q : Q) (t : Option Q) : Vars Q := .inr (.inr (.inl (s,q,t)))

def base (s : Bool) (q : Q) : Option Q → F
  | none => B.final q s
  | some _ => 0

def weightBy (s : Bool) (m : Fin 3) (q r : Q) (a : A) :=
  ∑ e ∈ univ.filter (B.enabled a q (if s then 1 else 0)),
    if code (B.move e) = m ∧ B.dst e = r then B.weight e else 0

def letterStep (s : Bool) (m : Move) (q r : Q) : WS A F :=
  terminal (B.weightBy s (code m) q r)

def riseRule (Y : Vars Q → WS A F) (s : Bool) (q r : Q) :=
  ∑ u, Y (st s .up q u) * Y (varH true u (some r))

def exitRule (s : Bool) (q : Q) : Option Q → WS A F
  | none => 0
  | some r => B.letterStep s .down q r

def endRule (Y : Vars Q → WS A F) (s : Bool) (q : Q) : Option Q → WS A F
  | some _ => 0
  | none => ∑ r, (B.final r true • B.letterStep s .up q r + Y (st s .up q r)*Y (varH true r none))

def rules (Y : Vars Q → WS A F) : Vars Q → WS A F
  | .inl (s,m,q,r) => terminal (B.weightBy s m q r)
  | .inr (.inl (s,q,r)) => riseRule Y s q r
  | .inr (.inr (.inl (s,q,t))) => B.exitRule s q t + B.endRule Y s q t +
    ∑ r, ((B.base s r t • B.letterStep s .stay q r + Y (st s .stay q r)*Y (varH s r t)) +
      (B.base s r t • riseRule Y s q r + Y (pair s q r)*Y (varH s r t)))
  | .inr (.inr (.inr _)) => 0

theorem rules_form (x : Vars Q) : Form (fun Y => B.rules Y x) := by
  have rise (s : Bool) (q r : Q) : Form (fun Y : Vars Q → WS A F => riseRule Y s q r) := by
    unfold riseRule
    apply Form.sum
    intro u
    exact Form.prod _ _
  rcases x with ⟨s,m,q,r⟩ | ⟨s,q,r⟩ | ⟨s,q,t⟩ | z
  · exact Form.atom _
  · exact rise _ _ _
  · simp only [rules]
    apply Form.add
    · apply Form.add
      · cases t with
        | none => exact Form.zero
        | some => exact Form.atom _
      cases t with
      | some => exact Form.zero
      | none =>
        simp only [endRule]
        apply Form.sum
        intro r
        exact ((Form.atom _).scale _).add (Form.prod _ _)
    apply Form.sum
    intro r
    exact (((Form.atom _).scale _).add (Form.prod _ _)).add (((rise _ _ _).scale _).add (Form.prod _ _))
  exact Form.zero

variable {B} {Y : Vars Q → WS A F}

def full (B : Machine A Q E F) (Y : Vars Q → WS A F) (s : Bool) (q : Q) (t : Option Q) :=
  B.base s q t • (1 : WS A F) + Y (varH s q t)

def above (B : Machine A Q E F) (Y : Vars Q → WS A F) (q : Q) : Option Q → WS A F
  | none => B.full Y true q none
  | some _ => 0

theorem expansion (eq : ∀ x, Y x = B.rules Y x) (s : Bool) (q : Q) (t : Option Q) :
    B.full Y s q t = B.base s q t • (1 : WS A F) + B.exitRule s q t +
      (∑ r, B.letterStep s .up q r * B.above Y r t) +
      (∑ r, (B.letterStep s .stay q r + Y (pair s q r))*B.full Y s r t) := by
  have step (m r) : Y (st s m q r) = B.letterStep s m q r := eq _
  have aux (r) : Y (pair s q r) = riseRule Y s q r := eq _
  have endEq : B.endRule Y s q t = ∑ r, B.letterStep s .up q r * B.above Y r t := by
    cases t <;> simp [endRule,above,full,base,step,mul_add]
  conv => lhs; rw [full,eq,varH,rules,endEq]
  rw [← add_assoc,← add_assoc]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [full,add_mul,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_one,mul_one,step,aux]

theorem pair_eq (eq : ∀ x, Y x = B.rules Y x) (s : Bool) (q r : Q) :
    Y (pair s q r) = ∑ u, B.letterStep s .up q u * B.full Y true u (some r) := by
  rw [show Y (pair s q r) = riseRule Y s q r from eq _]
  apply sum_congr rfl
  intro u _
  have h : Y (st s .up q u) = B.letterStep s .up q u := eq _
  simp [full,base,h]

end
end Woca.Machine
