module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Woca.Modular
open Finset

theorem central (r : ℕ) : 2^r ≤ Nat.centralBinom r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left r ih]

/-- The moduli need not be prime or coprime with any weight denominator. -/
theorem small_tests (z : ℤ) (r : ℕ) (pos : 0 < r) (bound : z.natAbs < 2^r) :
    z = 0 ↔ ∀ m : ℕ, 2 ≤ m → m ≤ 2*r → (z : ZMod m) = 0 := by
  refine ⟨by rintro rfl _ _ _; simp,?_⟩
  intro h
  by_contra ne
  have nz : z.natAbs ≠ 0 := by simp [ne]
  have div : Nat.centralBinom r ∣ z.natAbs := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_pos r).ne' nz).mp
    intro p hp
    rw [Nat.centralBinom_eq_two_mul_choose]
    apply (hp.pow_dvd_iff_le_factorization nz).mp
    let m := p^((2*r).choose r).factorization p
    have up : m ≤ 2*r :=
      Nat.pow_le_of_le_log (by omega) Nat.factorization_choose_le_log
    have pm : 0 < m := pow_pos hp.pos _
    by_cases one : m = 1
    · change m ∣ _
      rw [one]
      exact one_dvd _
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp (h m (by omega) up))
  exact bound.not_ge ((central r).trans (Nat.le_of_dvd (by omega) div))

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem entry_bound (T : Matrix V V ℤ) (b : ℕ)
    (row : ∀ i, ∑ j, (T i j).natAbs ≤ b) (n : ℕ) (i j : V) :
    ((T^n) i j).natAbs ≤ b^n := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ v, (T i v).natAbs * b^n := sum_le_sum fun v _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (ih v)
      _ = (∑ v, (T i v).natAbs)*b^n := (sum_mul ..).symm
      _ ≤ b^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (row i)

/-- Divide-and-conquer entry evaluation with an explicit depth budget.
No table of intermediate matrix powers occurs in the recursion. -/
def residue (T : Matrix V V ℤ) (m : ℕ) : ℕ → ℕ → V → V → ZMod m
  | 0, t, i, j => if t = 0 then if i = j then 1 else 0 else (T i j : ZMod m)
  | d+1, t, i, j => ∑ v, residue T m d (t/2) i v * residue T m d (t-t/2) v j

theorem residue_correct (T : Matrix V V ℤ) (m d t : ℕ) (ht : t ≤ 2^d) (i j : V) :
    residue T m d t i j = ((T^t) i j : ℤ) := by
  induction d generalizing t i j with
  | zero =>
    have : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases this with rfl|rfl <;> simp [residue,Matrix.one_apply]
  | succ d ih =>
    rw [pow_succ] at ht
    have eq : T^t = T^(t/2) * T^(t-t/2) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [residue,eq,Matrix.mul_apply,Int.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [ih _ (by omega),ih _ (by omega),Int.cast_mul]

theorem matrix_zero (T : Matrix V V ℤ) (a t : ℕ) (ha : 0 < a) (ht : 0 < t)
    (row : ∀ i, ∑ j, (T i j).natAbs < 2^a) (i j : V) :
    (T^t) i j = 0 ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ 2*(a*t) → residue T m (Nat.log 2 t+1) t i j = 0 := by
  have size : ((T^t) i j).natAbs < 2^(a*t) := by
    rw [pow_mul]
    apply lt_of_le_of_lt (entry_bound T (2^a-1) (fun v => Nat.le_sub_one_of_lt (row v)) _ i j)
    exact Nat.pow_lt_pow_left (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) ht.ne'
  rw [small_tests _ _ (Nat.mul_pos ha ht) size]
  have cap := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  simp only [residue_correct T _ _ _ cap]

end Woca.Modular
