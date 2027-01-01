module
public import Woca.Rules

@[expose] public section
namespace Woca.Machine
open Gap PowerSeries Finset
noncomputable section
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A]
variable (B : Machine A Q E F) (Y : Vars Q → WS A F)

def glue (s : Bool) (g : Q → WS A F) (q : Q) :=
  B.full Y s q none + ∑ r, B.full Y s q (some r) * g r

def cont : ℕ → Q → WS A F
  | 0 => B.glue Y false 0
  | n+1 => B.glue Y true (cont n)

theorem glue_eq (eq : ∀ x, Y x = B.rules Y x) (s : Bool) (g : Q → WS A F) (q : Q) :
    B.glue Y s g q = B.final q s • (1 : WS A F) + (∑ r, B.letterStep s .down q r*g r) +
      (∑ r, B.letterStep s .up q r * B.full Y true r none) +
      (∑ r, (B.letterStep s .stay q r + Y (pair s q r))*B.glue Y s g r) := by
  let R := fun r => B.letterStep s .stay q r + Y (pair s q r)
  have ex (t : Q) : B.full Y s q (some t) = B.letterStep s .down q t +
      ∑ r, R r * B.full Y s r (some t) := by
    rw [expansion eq s q (some t)]
    simp [R,base,exitRule,above]
  have en : B.full Y s q none = B.final q s • (1 : WS A F) +
      (∑ r, B.letterStep s .up q r * B.full Y true r none) + ∑ r, R r * B.full Y s r none := by
    rw [expansion eq s q none]
    simp [R,base,exitRule,above]
  have cross : (∑ t, (∑ r, R r * B.full Y s r (some t))*g t) =
      ∑ r, R r * ∑ t, B.full Y s r (some t)*g t := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  conv => lhs; rw [glue,en]; enter [2,2,t]; rw [ex t,add_mul]
  rw [sum_add_distrib,cross]
  simp only [glue,mul_add,sum_add_distrib,R]
  abel

theorem resolve (eq : ∀ x, Y x = B.rules Y x) (s : Bool) (g : Q → WS A F) (q : Q) :
    B.glue Y s g q = B.final q s • (1 : WS A F) + (∑ r, B.letterStep s .down q r*g r) +
      (∑ r, B.letterStep s .stay q r * B.glue Y s g r) +
      (∑ r, B.letterStep s .up q r * B.glue Y true (B.glue Y s g) r) := by
  have cross : (∑ r, Y (pair s q r) * B.glue Y s g r) =
      ∑ u, B.letterStep s .up q u * ∑ r, B.full Y true u (some r)*B.glue Y s g r := by
    simp only [pair_eq eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  conv => lhs; rw [glue_eq B Y eq]; simp only [add_mul,sum_add_distrib,cross]
  have h (u) : B.glue Y true (B.glue Y s g) u =
    B.full Y true u none + ∑ r, B.full Y true u (some r)*B.glue Y s g r := rfl
  simp only [h,mul_add,sum_add_distrib]
  abel

theorem cont_eq (eq : ∀ x, Y x = B.rules Y x) (n : ℕ) (q : Q) :
    let s := decide (0 < n)
    B.cont Y n q = B.final q s • (1 : WS A F) + (∑ r, B.letterStep s .down q r * B.cont Y (n-1) r) +
      (∑ r, B.letterStep s .stay q r * B.cont Y n r) +
      (∑ r, B.letterStep s .up q r * B.cont Y (n+1) r) := by
  cases n with
  | zero =>
    have no (r : Q) : B.letterStep false .down q r = 0 := by
      have w (a : A) : B.weightBy false (code .down) q r a = 0 := by
        apply sum_eq_zero
        intro e he
        have en : B.move e ≠ .down := fun h => Nat.not_lt_zero _ ((mem_filter.mp he).2.2.2.2 h)
        have ne : code (B.move e) ≠ code .down := by cases hm : B.move e <;> simp_all [code]
        exact ite_eq_right (fun h => ne h.1)
      simp [letterStep,terminal,w]
    simpa [cont,no] using B.resolve Y eq false 0 q
  | succ n => exact B.resolve Y eq true (B.cont Y n) q

end
end Woca.Machine
