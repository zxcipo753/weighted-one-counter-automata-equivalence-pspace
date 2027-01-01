module
public import Woca.Sweep
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
namespace Woca.Counter
noncomputable section
open Finset

def primeAt := Nat.nth Nat.Prime
theorem primeAt_prime (i) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
theorem primes_inj : Function.Injective primeAt :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

def small (s : Store) := (Function.support s).Finite
def number (s : Store) := ∏ᶠ i, primeAt i ^ s i

theorem small.set {s : Store} (h : small s) (i a) : small (sets s i a) := by
  apply (Set.Finite.insert i h).subset
  intro j hj
  by_cases e : j = i
  · exact Or.inl e
  exact Or.inr (by simpa [Function.mem_support,e] using hj)

theorem number_prod {s : Store} {S : Finset ℕ} (h : Function.support s ⊆ ↑S) :
    number s = ∏ i ∈ S, primeAt i^s i := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  exact h (show s i ≠ 0 from fun z => hi (by simp [z]))

theorem packing {s : Store} (h : small s) (i : ℕ) :
    ∃ a, ¬ primeAt i ∣ a ∧ ∀ k, number (sets s i k) = primeAt i^k*a := by
  classical
  let S := (show (Function.support s).Finite from h).toFinset.erase i
  refine ⟨∏ j ∈ S, primeAt j^s j,?_,?_⟩
  · intro d
    have pi := (primeAt_prime i).prime
    obtain ⟨j,hj,p⟩ := (pi.dvd_finsetProd_iff _).mp d
    have e := (Nat.prime_dvd_prime_iff_eq (primeAt_prime i) (primeAt_prime j)).mp
      (pi.dvd_of_dvd_pow p)
    exact (mem_erase.mp hj).1 (primes_inj e.symm)
  intro k
  have sub : Function.support (sets s i k) ⊆ ↑(insert i S : Finset ℕ) := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    simp [S,e,show j ∈ Function.support s from by simpa [Function.mem_support,e] using hj]
  rw [number_prod sub,prod_insert (by simp [S]),sets_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [sets_diff _ _ (mem_erase.mp hj).1]

theorem reset (s : Store) (i : ℕ) : sets s i (s i) = s := by
  funext j; unfold sets; split <;> grind

theorem number_inc {s : Store} (h : small s) (i : ℕ) :
    number (sets s i (s i+1)) = number s * primeAt i := by
  obtain ⟨a,_,e⟩ := packing h i
  have eq := e (s i)
  rw [reset] at eq
  rw [e,eq,pow_succ,Nat.mul_right_comm]

theorem number_dec {s : Store} (h : small s) {i k : ℕ} (e : s i = k+1) :
    number s = number (sets s i k) * primeAt i := by
  obtain ⟨a,_,f⟩ := packing h i
  have eq := f (s i)
  rw [reset] at eq
  rw [eq,f,e,pow_succ,Nat.mul_right_comm]

theorem number_zero {s : Store} (h : small s) (i : ℕ) :
    ¬ primeAt i ∣ number s ↔ s i = 0 := by
  obtain ⟨a,b,f⟩ := packing h i
  have eq := f (s i)
  rw [reset] at eq
  rw [eq]
  cases s i with
  | zero => simp [b]
  | succ k => simp [pow_succ',mul_assoc]

theorem initial_small (n : ℕ) : small (initialStore n) := by
  have h : small (fun _ => 0) := by simp [small,Function.support]
  exact h.set 0 n

theorem initial_number (n : ℕ) : number (initialStore n) = 2^n := by
  have h : Function.support (initialStore n) ⊆ ↑({0} : Finset ℕ) := by
    intro i hi
    by_contra e
    simp [initialStore,sets,Function.mem_support,show i ≠ 0 by simpa using e] at hi
  rw [number_prod h,prod_singleton]
  simp [initialStore,primeAt,Nat.nth_prime_zero_eq_two]

end
end Woca.Counter
