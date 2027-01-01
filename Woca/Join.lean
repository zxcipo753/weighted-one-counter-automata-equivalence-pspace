module
public import Woca.Normalize

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F}
variable (Y : Head Q → Steps A F)

def connect (s : Bool) (g : Q → Steps A F) (q : Q) :=
  Y (s,q,none) + ∑ r, Y (s,q,some r) * g r

def rebuild : ℕ → Q → Steps A F
  | 0 => connect Y false 0
  | n+1 => connect Y true (rebuild n)

omit [Fintype E] [Fintype A] in
theorem join_edge (s : Bool) (e : E) (g : Q → Steps A F) :
    B.afterEdge Y s e none + (∑ t, B.afterEdge Y s e (some t) * g t) =
    (match B.move e with
      | .down => g
      | .stay => connect Y s g
      | .up => connect Y true (connect Y s g)) (B.dst e) := by
  cases m : B.move e with
  | down => simp [afterEdge,m,ite_mul]
  | stay => simp [afterEdge,m,connect]
  | up =>
    simp only [afterEdge,m,ite_true,reduceCtorEq,ite_false,zero_add,connect,mul_add,
      sum_add_distrib,sum_mul,mul_sum,mul_assoc]
    rw [add_assoc]
    congr 2
    rw [sum_comm]

variable {Y}
theorem Solves.connect_eq (h : B.Solves Y) (s : Bool) (g : Q → Steps A F) (q : Q) :
    connect Y s g q = C (B.final q s • (1 : WS A F)) +
      ∑ e ∈ B.outgoing s q, B.factor e * (match B.move e with
        | .down => g
        | .stay => connect Y s g
        | .up => connect Y true (connect Y s g)) (B.dst e) := by
  unfold connect
  conv => lhs; rw [h,stepMap]; arg 2; arg 2; ext r; rw [h,stepMap]
  simp only [base,zero_smul,map_zero,zero_add,sum_mul,mul_assoc]
  rw [add_assoc,sum_comm (s := univ) (t := B.outgoing s q),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← mul_sum,← mul_add,join_edge]
  rfl

theorem Solves.rebuild_eq (h : B.Solves Y) (q : Q) (n : ℕ) :
    rebuild Y n q = C (B.finish q n • (1 : WS A F)) +
      ∑ e ∈ B.outgoing (decide (0<n)) q, B.factor e * rebuild Y ((B.move e).next n) (B.dst e) := by
  cases n with
  | zero =>
    rw [rebuild,h.connect_eq]
    congr 1
    apply sum_congr rfl
    intro e he
    have ok : B.legal false q e := (mem_filter.mp he).2
    cases m : B.move e with
    | down => exact (Bool.false_ne_true (ok.2.2.1 m)).elim
    | stay => rfl
    | up => rfl
  | succ n =>
    rw [rebuild,h.connect_eq]
    congr 1
    apply sum_congr rfl
    intro e _
    cases B.move e <;> rfl

theorem Solves.rebuild_coeff (h : B.Solves Y) (q : Q) (n k : ℕ) :
    coeff (k+1) (rebuild Y n q) =
      ∑ e ∈ B.outgoing (decide (0<n)) q, B.token e *
        coeff k (rebuild Y ((B.move e).next n) (B.dst e)) := by
  rw [h.rebuild_eq]
  simp only [map_add,map_sum,coeff_C,Nat.succ_ne_zero,ite_false,zero_add,
    factor,mul_assoc,coeff_succ_X_mul,coeff_C_mul]

end
end Woca.Machine
