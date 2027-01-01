module
public import Woca.Prefix
public import Woca.Specialize
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace Woca
noncomputable section
open PowerSeries Matrix Finset
variable {F I Q : Type*} [Field F]

abbrev Bi (F : Type*) [Field F] := Polynomial (Polynomial F)
abbrev Rows (F : Type*) [Field F] := PowerSeries (PowerSeries F)
def expandZ : Bi F →+* Rows F :=
  Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)

theorem expandZ_coeff (P : Bi F) (j : ℕ) :
    coeff j (expandZ P) = (P.coeff j : PowerSeries F) := by
  change coeff j ((P.map Polynomial.coeToPowerSeries.ringHom : Polynomial (PowerSeries F)) : Rows F) = _
  rw [Polynomial.coeff_coe,Polynomial.coeff_map]
  rfl

theorem expandZ_C (c : Polynomial F) : expandZ (Polynomial.C c) = C (c : PowerSeries F) := by
  apply PowerSeries.ext
  intro n
  rw [expandZ_coeff,Polynomial.coeff_C,coeff_C]
  split <;> simp

theorem expandZ_X : expandZ (Polynomial.X : Bi F) = X := by
  apply PowerSeries.ext
  intro n
  rw [expandZ_coeff,Polynomial.coeff_X,coeff_X]
  split <;> simp_all [eq_comm]

theorem expandZ_inj : Function.Injective (expandZ (F := F)) := by
  intro P Q e
  apply Polynomial.ext
  intro n
  apply Polynomial.coe_injective F
  rw [← expandZ_coeff,← expandZ_coeff,e]

def Low (m : ℕ) (z : Rows F) := ∀ j, m < j → coeff j z = 0

namespace Low
variable {m n : ℕ} {x y : Rows F}

theorem of_degree {P : Bi F} (d : P.natDegree ≤ m) : Low m (expandZ P) := by
  intro j hj
  rw [expandZ_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt hj)]
  simp

theorem plus (h : Low m x) (g : Low m y) : Low m (x+y) :=
  fun j hj => by rw [map_add,h j hj,g j hj,add_zero]

theorem minus (h : Low m x) (g : Low m y) : Low m (x-y) :=
  fun j hj => by rw [map_sub,h j hj,g j hj,sub_zero]

theorem prod (h : Low m x) (g : Low n y) : Low (m+n) (x*y) := by
  intro j hj
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨u,v⟩ mem
  have e : u+v = j := mem_antidiagonal.mp mem
  dsimp only
  by_cases a : m < u
  · rw [h u a,zero_mul]
  rw [g v (by omega),mul_zero]

theorem scale (a : PowerSeries F) (h : Low m x) : Low m (C a*x) :=
  fun j hj => by rw [coeff_C_mul,h j hj,mul_zero]

theorem total (s : Finset I) (f : I → Rows F) (h : ∀ i ∈ s, Low m (f i)) :
    Low m (∑ i ∈ s, f i) :=
  fun j hj => by rw [map_sum]; exact sum_eq_zero fun i hi => h i hi j hj

theorem mono (h : Low m x) (e : m ≤ n) : Low n x := fun j hj => h j (e.trans_lt hj)

theorem vanish (h : Low m x) (z : ∀ j : Fin (m+1), coeff j.val x = 0) : x = 0 := by
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  by_cases hj : m < j
  · exact h j hj
  exact z ⟨j,by omega⟩

end Low

variable [Fintype Q] [DecidableEq Q]
open Polynomial (natDegree)
theorem det_radius (T : Matrix Q Q (Bi F)) (d : Q → ℕ)
    (b : ∀ i j, (T i j).natDegree ≤ d i) : T.det.natDegree ≤ ∑ i, d i := by
  rw [← det_transpose,det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p _
  rw [Units.smul_def]
  apply (Polynomial.natDegree_smul_le ..).trans
  exact (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => b _ _)

theorem adj_radius (T : Matrix Q Q (Bi F)) (b : ∀ i j, (T i j).natDegree ≤ 2)
    (i j : Q) : (T.adjugate i j).natDegree + 2 ≤ 2*Fintype.card Q := by
  rw [adjugate_apply]
  let d := fun r => if r = j then 0 else 2
  have e : (∑ r, d r) + 2 = 2*Fintype.card Q := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    have a : (∑ r ∈ univ.erase j, d r) = ∑ _r ∈ univ.erase j, 2 :=
      sum_congr rfl fun _ hr => ite_eq_right (mem_erase.mp hr).1
    have pos := Fintype.card_pos_iff.mpr (Nonempty.intro j)
    rw [a,sum_const,card_erase_of_mem (mem_univ j),card_univ,show d j = 0 by simp [d]]
    simp; omega
  rw [← e]
  apply Nat.add_le_add_right
  apply det_radius
  intro r s
  by_cases h : r = j
  · subst r
    rw [updateRow_self,Pi.single_apply]
    split <;> simp
  rw [updateRow_ne h,show d r = 2 from ite_eq_right h]
  exact b _ _

end
end Woca
