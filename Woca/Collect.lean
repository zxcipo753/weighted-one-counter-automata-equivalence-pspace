module
public import Woca.Length

@[expose] public section
namespace Woca
noncomputable section
open Finset PowerSeries
variable {R I : Type*} [Ring R]

/-- Removing an auxiliary step marker by coefficientwise stabilization.
The coefficient ring need not commute. -/
abbrev Tower (R : Type*) [Ring R] := PowerSeries (PowerSeries R)
def partialSum (H : Tower R) (n : ℕ) := ∑ i ∈ range n, coeff i H

def Collect (H : Tower R) (g : PowerSeries R) := ∀ l, ∃ t : ℕ,
  ∀ n, t ≤ n → coeff l (partialSum H n) = coeff l g

namespace Collect
variable {H K : Tower R} {g h : PowerSeries R}

theorem exists_of_finite (fin : ∀ l, ∃ k, ∀ i ≥ k, coeff l (coeff i H) = 0) :
    ∃ g, Collect H g := by
  choose k zero using fin
  refine ⟨PowerSeries.mk fun l => coeff l (partialSum H (k l)),fun l => ⟨k l,?_⟩⟩
  intro n le
  rw [coeff_mk,partialSum,partialSum,map_sum,map_sum]
  symm
  apply sum_subset (range_mono le)
  intro i _ hi
  exact zero _ _ (le_of_not_gt (mt mem_range.mpr hi))

theorem unique (u : Collect H g) (v : Collect H h) : g = h := by
  apply PowerSeries.ext
  intro l
  obtain ⟨n,hn⟩ := u l
  obtain ⟨m,hm⟩ := v l
  exact (hn _ (le_max_left n m)).symm.trans (hm _ (le_max_right n m))

theorem constant (g : PowerSeries R) : Collect (C g) g := by
  intro l
  refine ⟨1,fun n hn => ?_⟩
  have m : 0 ∈ range n := mem_range.mpr hn
  simp [partialSum,coeff_C,m]

theorem zero : Collect (0 : Tower R) 0 := by simpa using constant (0 : PowerSeries R)

theorem mark (g : PowerSeries R) : Collect (X * C g) g := by
  intro l
  refine ⟨2,fun n hn => ?_⟩
  have m : 1 ∈ range n := mem_range.mpr hn
  simp [partialSum,coeff_mul_C,coeff_X,ite_mul,m]

theorem add (u : Collect H g) (v : Collect K h) : Collect (H+K) (g+h) := by
  intro l
  obtain ⟨n,hn⟩ := u l
  obtain ⟨m,hm⟩ := v l
  refine ⟨max n m,fun t ht => ?_⟩
  simp only [partialSum,map_add,sum_add_distrib]
  exact congrArg₂ (· + ·) (hn t (by omega)) (hm t (by omega))

theorem total (s : Finset I) (f : I → Tower R) (a : I → PowerSeries R)
    (h : ∀ i ∈ s, Collect (f i) (a i)) :
    Collect (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R := R))
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ g => h _ (mem_insert_of_mem g))

theorem convolution {a b : ℕ → R} {x y : R} {m n : ℕ}
    (aa : ∀ k ≥ m, ∑ i ∈ range k, a i = x)
    (bb : ∀ k ≥ n, ∑ i ∈ range k, b i = y)
    (k : ℕ) (le : m+n ≤ k) :
    ∑ t ∈ range k, ∑ ij ∈ antidiagonal t, a ij.1 * b ij.2 = x*y := by
  have vanish (i : ℕ) (hi : m ≤ i) : a i = 0 := by
    have e := aa (i+1) (by omega)
    rw [sum_range_succ,aa i hi,add_eq_left] at e
    exact e
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_range_diag_flip _ (fun i j => a i * b j),← aa k (by omega),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  by_cases il : m ≤ i
  · simp [vanish i il]
  rw [bb _ (by omega)]

theorem mul (u : Collect H g) (v : Collect K h) : Collect (H*K) (g*h) := by
  intro l
  choose m hm using u
  choose n hn using v
  let b := fun ij : ℕ × ℕ => m ij.1 + n ij.2
  refine ⟨(antidiagonal l).sup b,fun k le => ?_⟩
  simp only [partialSum,map_sum,coeff_mul]
  conv => lhs; arg 2; ext t; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun ij hi => ?_
  refine convolution (a := fun i => coeff ij.1 (coeff i H)) (b := fun i => coeff ij.2 (coeff i K))
    (m := m ij.1) (n := n ij.2) ?_ ?_ k ((le_sup (f := b) hi).trans le)
  · intro t h
    simpa only [partialSum,map_sum] using hm ij.1 t h
  intro t h
  simpa only [partialSum,map_sum] using hn ij.2 t h

end Collect
end
end Woca
