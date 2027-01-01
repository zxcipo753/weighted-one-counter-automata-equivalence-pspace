module
public import Woca.Complete

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries
open scoped Classical
variable {A Q E F I : Type*} [Field F] [Fintype E] [Fintype Q]
variable (B : Machine (Option A) Q E F)

def spike (q : Q) (h : ℕ) : Test Q F := fun r j => if r = q ∧ j = h then 1 else 0

def front (x : List A) (q : Q) : PowerSeries (PowerSeries F) :=
  PowerSeries.mk fun j => B.post x (spike q j)

theorem front_coeff (x : List A) (q : Q) (j : ℕ) :
    coeff j (B.front x q) = B.post x (spike q j) := by simp [front]

def clip (g : Test Q F) (n : ℕ) : Test Q F :=
  ∑ q, ∑ h ∈ range (n+1), g q h • spike q h

theorem post_clip (x : List A) (g : Test Q F) {n i : ℕ} (le : i ≤ n) :
    coeff i (B.post x (clip g n)) = coeff i (B.post x g) := by
  rw [post_coeff,post_coeff,start_sum,start_sum]
  apply sum_congr rfl
  intro q _
  congr 1
  apply exact_local
  intro r h hh
  have mem := mem_range.mpr (show h < n+1 by omega)
  simp only [clip,Finset.sum_apply,Pi.smul_apply,spike]
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp [mem,smul_eq_mul,mul_ite]
  intro j _ ne
  simp [Ne.symm ne]

variable [Fintype I]
variable (c : I → PowerSeries F) (x : I → List A)

theorem front_faithful (z : ∀ q, (∑ i, C (c i) * B.front (x i) q) = 0) (g : Test Q F) :
    ∑ i, c i * B.post (x i) g = 0 := by
  have del (q : Q) (h : ℕ) : ∑ i, c i * B.post (x i) (spike q h) = 0 := by
    simpa only [map_sum,coeff_C_mul,front_coeff,map_zero] using congrArg (coeff h) (z q)
  ext n
  have clipZero : ∑ i, c i * B.post (x i) (clip g n) = 0 := by
    simp only [clip,map_sum,map_smul,mul_sum,mul_smul_comm]
    rw [sum_comm]
    apply sum_eq_zero
    intro q _
    rw [sum_comm]
    apply sum_eq_zero
    intro h _
    rw [← smul_sum,del,smul_zero]
  rw [← clipZero,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨j,k⟩ mem
  have e : j+k = n := mem_antidiagonal.mp mem
  rw [B.post_clip _ g (show k ≤ n by omega)]

theorem front_suffix (z : ∀ q, (∑ i, C (c i) * B.front (x i) q) = 0)
    (y : List A) (g : Test Q F) : ∑ i, c i * B.post (x i ++ y) g = 0 := by
  induction y using List.reverseRecOn generalizing g with
  | nil => simpa only [List.append_nil] using B.front_faithful c x z g
  | append_singleton y a ih =>
    let H := fun g : Test Q F => ∑ i, c i * B.post (x i ++ (y ++ [a])) g
    have eq (f : Test Q F) : H f = X * H (B.run [none] f) := by
      unfold H
      conv => lhs; arg 2; ext i; rw [← List.append_assoc,post_last,mul_left_comm,mul_add]
      rw [← mul_sum,sum_add_distrib,ih,add_zero]
      simp only [List.append_assoc]
    change H g = 0
    ext n
    rw [map_zero]
    induction n generalizing g with
    | zero => rw [eq]; simp
    | succ n h => rw [eq]; simp [h]

end
end Woca.Machine
