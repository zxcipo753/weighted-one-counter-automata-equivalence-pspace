module
public import Woca.Collect
public import Woca.Complete

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F R : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A] [Ring R]
variable (B : Machine (Option A) Q E F)

abbrev Steps (A F : Type*) [Field F] := Tower (Words A F)

def token (e : E) : WS A F :=
  match B.letter e with
  | none => B.weight e • (1 : WS A F)
  | some a => terminal (fun b => if b = a then B.weight e else 0)

def factor (e : E) : Steps A F := X * C (B.token e)

def afterEdge (Y : Head Q → R) (s : Bool) (e : E) (t : Option Q) : R :=
  match B.move e with
  | .down => if t = some (B.dst e) then 1 else 0
  | .stay => Y (s,B.dst e,t)
  | .up => (if t = none then Y (true,B.dst e,none) else 0) +
      ∑ r, Y (true,B.dst e,some r) * Y (s,r,t)

def outgoing (s : Bool) (q : Q) := univ.filter (B.legal s q)

def stepMap (Y : Head Q → Steps A F) (x : Head Q) : Steps A F :=
  C (B.base x.1 x.2.1 x.2.2 • (1 : WS A F)) +
  ∑ e ∈ B.outgoing x.1 x.2.1, B.factor e * B.afterEdge Y x.1 e x.2.2

def Solves (Y : Head Q → Steps A F) := ∀ x, Y x = B.stepMap Y x

omit [Fintype E] [Fintype A] [Field F] in
theorem after_congr {Y Z : Head Q → PowerSeries R} {n : ℕ}
    (same : ∀ m ≤ n, ∀ x, coeff m (Y x) = coeff m (Z x))
    (s : Bool) (e : E) (t : Option Q) :
    coeff n (B.afterEdge Y s e t) = coeff n (B.afterEdge Z s e t) := by
  unfold afterEdge
  cases B.move e with
  | down => rfl
  | stay => exact same _ le_rfl _
  | up =>
    rw [map_add,map_add,map_sum,map_sum]
    congr 1
    · split
      · exact same _ le_rfl _
      rfl
    apply sum_congr rfl
    intro r _
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ mem
    have h : i+j = n := mem_antidiagonal.mp mem
    dsimp only
    rw [same i (by omega),same j (by omega)]

theorem step_congr {Y Z : Head Q → Steps A F} {n : ℕ}
    (same : ∀ m < n, ∀ x, coeff m (Y x) = coeff m (Z x)) (x : Head Q) :
    coeff n (B.stepMap Y x) = coeff n (B.stepMap Z x) := by
  rw [stepMap,stepMap,map_add,map_add,map_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [factor,mul_assoc,mul_assoc]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_C_mul,coeff_C_mul,
      B.after_congr (Y := Y) (Z := Z) (n := n) (fun i h => same i (by omega))]

theorem descent_exists : ∃ Y, B.Solves Y := by
  let Z := fun n => (B.stepMap)^[n] (0 : Head Q → Steps A F)
  have step (n) : Z (n+1) = B.stepMap (Z n) := Function.iterate_succ_apply' _ _ _
  have stable (n i : ℕ) (h : n < i) (x : Head Q) :
      coeff n (Z (n+1) x) = coeff n (Z i x) := by
    induction n using Nat.strong_induction_on generalizing i x with
    | h n ih =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [step,step]
      apply step_congr
      intro k hk u
      exact (ih k hk n hk u).symm.trans (ih k hk j (by omega) u)
  let Y : Head Q → Steps A F := fun x => PowerSeries.mk fun n => coeff n (Z (n+1) x)
  refine ⟨Y,fun x => ?_⟩
  apply PowerSeries.ext
  intro n
  rw [show coeff n (Y x) = coeff n (Z (n+1) x) by simp [Y],step]
  apply step_congr
  intro k hk u
  simpa only [Y,coeff_mk] using (stable k n hk u).symm

end
end Woca.Machine
