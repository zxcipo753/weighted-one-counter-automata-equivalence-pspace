module
public import Woca.Multiplier

@[expose] public section
namespace Woca.Machine
noncomputable section
open Matrix PowerSeries Finset Submodule Module
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [DecidableEq Q]
variable (B : Machine (Option A) Q E F)

abbrev Short (A : Type*) (L : ℕ) := {v : List A // v.length ≤ L}
variable {L m : ℕ}
variable (T : Short A L → Matrix Q Q (Bi F))

def flatCol (m : ℕ) (v : Short A L) (i : Q × Q × Fin (m+1)) :=
  (T v i.1 i.2.1).coeff i.2.2.val

structure RelationRow (m : ℕ) where
  pre : List A
  n : ℕ
  v : Fin n → Short A L
  c : Fin n → Polynomial F
  rel : ∑ i, c i • flatCol T m (v i) = 0

namespace RelationRow
variable {T}
variable (d : RelationRow T m)

def word (i : Fin d.n) := d.pre ++ (d.v i).val

def total (B : Machine (Option A) Q E F) (y : List A) :=
  ∑ i, d.c i * B.totalPoly (d.word i ++ y)

def measured (B : Machine (Option A) Q E F) (y : List A) := (d.total B y).eval 1

def distribution (B : Machine (Option A) Q E F) (q : Q) :=
  expandZ (B.resolvent.det^L) *
    ∑ i, C (d.c i : PowerSeries F) * B.front (d.word i) q

omit [Fintype Q] [DecidableEq Q] in
theorem polynomial_zero (bd : ∀ v s r, (T v s r).natDegree ≤ m) (s r : Q) :
    ∑ i, Polynomial.C (d.c i) * T (d.v i) s r = 0 := by
  apply Polynomial.ext
  intro j
  rw [Polynomial.finsetSum_coeff,Polynomial.coeff_zero]
  simp only [Polynomial.coeff_C_mul]
  by_cases h : j ≤ m
  · have e := congrFun d.rel (s,r,⟨j,Nat.lt_succ_of_le h⟩)
    simpa only [Finset.sum_apply,Pi.smul_apply,flatCol,smul_eq_mul,Pi.zero_apply] using e
  exact sum_eq_zero fun i _ => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((bd _ _ _).trans_lt (by omega)),mul_zero]

theorem low_distribution (bd : ∀ v s r, (T v s r).natDegree ≤ m)
    (err : ∀ v x s, Low m (expandZ (B.resolvent.det^L) * B.front (x++v.val) s -
        (B.front x ᵥ* embMat (T v)) s)) (r : Q) :
    Low m (d.distribution B r) := by
  have cancel : ∑ i, C (d.c i : PowerSeries F) * (B.front d.pre ᵥ* embMat (T (d.v i))) r = 0 := by
    simp only [vecMul,dotProduct,embMat,RingHom.mapMatrix_apply,Matrix.map_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro s _
    have u := congrArg expandZ (d.polynomial_zero bd s r)
    simp only [map_sum,map_mul,expandZ_C,map_zero] at u
    rw [show (∑ i, C (d.c i : PowerSeries F) * (B.front d.pre s * expandZ (T (d.v i) s r))) =
      B.front d.pre s * ∑ i, C (d.c i : PowerSeries F) * expandZ (T (d.v i) s r) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..,u,mul_zero]
  unfold distribution
  rw [← sub_zero (expandZ _ * _),← cancel,mul_sum,← sum_sub_distrib]
  apply Low.total
  intro i _
  rw [mul_left_comm,← mul_sub]
  exact Low.scale _ (err (d.v i) d.pre r)

def record (B : Machine (Option A) Q E F) (i : Q × Fin (m+1)) :=
  coeff i.2.val (d.distribution B i.1)

variable {n : ℕ} (D : Fin n → RelationRow T m) (c : Fin n → PowerSeries F)

theorem lift_zero (bd : ∀ v s r, (T v s r).natDegree ≤ m)
    (err : ∀ v x s, Low m (expandZ (B.resolvent.det^L) * B.front (x++v.val) s -
        (B.front x ᵥ* embMat (T v)) s))
    (z : (∑ i, c i • (D i).record B) = 0) (q : Q) :
    ∑ i : Σ j, Fin (D j).n, C (c i.1 * ((D i.1).c i.2 : PowerSeries F)) *
        B.front ((D i.1).word i.2) q = 0 := by
  have h : Low m (∑ j, C (c j) * (D j).distribution B q) :=
    Low.total _ _ fun j _ => Low.scale _ ((D j).low_distribution B bd err q)
  have zero := h.vanish fun k => by
    simpa only [map_sum,coeff_C_mul,Finset.sum_apply,Pi.smul_apply,record,
      Pi.zero_apply,smul_eq_mul] using congrFun z (q,k)
  have nz : expandZ (B.resolvent.det^L) ≠ 0 := fun e =>
    pow_ne_zero L B.det_nonzero (expandZ_inj (e.trans (map_zero _).symm))
  apply mul_left_cancel₀ nz
  rw [Fintype.sum_sigma,mul_zero]
  refine Eq.trans ?_ zero
  simp only [distribution,mul_sum,map_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem residual_rank (good : B.FiniteSuccess) (bd : ∀ v s r, (T v s r).natDegree ≤ m)
    (err : ∀ v x s, Low m (expandZ (B.resolvent.det^L) * B.front (x++v.val) s -
        (B.front x ᵥ* embMat (T v)) s)) :
    let U := span F (Set.range fun d : RelationRow T m => d.measured B)
    Module.Finite F U ∧ finrank F U ≤ Fintype.card (Q × Fin (m+1)) := by
  refine series_rank (fun d : RelationRow T m => d.measured B) (fun d => d.record B)
    (fun d => d.total B) (fun _ _ => rfl) ?_
  intro k D c zero y
  have e := B.front_suffix
    (fun i : Σ j, Fin (D j).n => c i.1 * ((D i.1).c i.2 : PowerSeries F))
    (fun i => (D i.1).word i.2) (lift_zero B D c bd err zero) y B.finish
  rw [Fintype.sum_sigma] at e
  have cast (j : Fin k) : ((D j).total B y : PowerSeries F) =
      ∑ i, ((D j).c i : PowerSeries F) * B.post ((D j).word i ++ y) B.finish := by
    change Polynomial.coeToPowerSeries.ringHom (∑ i, (D j).c i * B.totalPoly ((D j).word i ++ y)) = _
    have he (p : Polynomial F) : Polynomial.coeToPowerSeries.ringHom p = (p : PowerSeries F) := rfl
    simp only [map_sum,map_mul]
    simp only [he,B.series_total good]
  simp only [cast,mul_sum]
  simpa only [mul_assoc] using e

end RelationRow
end
end Woca.Machine
