module
public import Woca.Intervals
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

namespace Woca.Gap
open Finset Matrix PowerSeries OrderBound
noncomputable section
variable {I σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]

def leftOp (β : σ → σ → σ → F) (i : I) : Matrix σ σ (MvPolynomial (I × σ) F) :=
  Matrix.of fun s b => ∑ a, MvPolynomial.C (β s a b) * MvPolynomial.X (i,a)

def rightOp (β : σ → σ → σ → F) (j : I) : Matrix σ σ (MvPolynomial (I × σ) F) :=
  Matrix.of fun s a => ∑ b, MvPolynomial.C (β s a b) * MvPolynomial.X (j,b)

def pencil (β : σ → σ → σ → F) (i j : I) := 1 - leftOp β i - rightOp β j

theorem pencil_affine (β : σ → σ → σ → F) (i j : I) (s a : σ) :
    (pencil β i j s a).totalDegree ≤ 1 := by
  simp only [pencil,Matrix.sub_apply,leftOp,rightOp,Matrix.of_apply,Matrix.one_apply]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  refine max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_
  · split <;> simp
  all_goals
    apply degree_sum
    intro t _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem pencil_eval (β : σ → σ → σ → F) (y : I → σ → PowerSeries F) (i j : I)
    (v : σ → Gr I F) (s : σ) :
    ((evalG y).mapMatrix (pencil β i j)).mulVec v s = v s -
      bil β (fun t => tag i (y i t)) v s - bil β v (fun t => tag j (y j t)) s := by
  rw [pencil,map_sub,map_sub,map_one,sub_mulVec,sub_mulVec,one_mulVec,Pi.sub_apply,Pi.sub_apply]
  congr 1
  · congr 1
    simp only [bil,mulVec,dotProduct,AlgHom.mapMatrix_apply,Matrix.map_apply,leftOp,Matrix.of_apply,
      evalG,map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [bil,mulVec,dotProduct,AlgHom.mapMatrix_apply,Matrix.map_apply,rightOp,Matrix.of_apply,
    evalG,map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,Finset.sum_mul,mul_assoc]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_comm _ (v a)]

theorem pencil_unit (β : σ → σ → σ → F) (y : I → σ → PowerSeries F)
    (zero : ∀ i s, constantCoeff (y i s) = 0) (i j : I) :
    constantCoeff (evalG y (pencil β i j).det) = 1 := by
  have van (r : I) (t : σ) : constantCoeff (tag r (y r t)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,tag,RingHom.comp_apply,coeff_rescale,coeff_map,
      coeff_zero_eq_constantCoeff,zero,map_zero,mul_zero]
  rw [AlgHom.map_det,RingHom.map_det]
  suffices constantCoeff.mapMatrix ((evalG y).mapMatrix (pencil β i j)) = 1 by
    rw [this,det_one]
  simp only [pencil,map_sub,map_one]
  have h : constantCoeff.mapMatrix ((evalG y).mapMatrix (leftOp β i)) = 0 := by
    ext s a
    simp [RingHom.mapMatrix_apply,AlgHom.mapMatrix_apply,evalG,leftOp,van]
  have g : constantCoeff.mapMatrix ((evalG y).mapMatrix (rightOp β j)) = 0 := by
    ext s a
    simp [RingHom.mapMatrix_apply,AlgHom.mapMatrix_apply,evalG,rightOp,van]
  rw [h,g,sub_zero,sub_zero]

variable {k : ℕ}

/-- Cutoff for the off-diagonal interval recurrence. -/
theorem interval_cutoff (hk : 0 < k) (β : σ → σ → σ → F)
    (b c : Fin (k+1) → σ → F) (y : Fin (k+1) → σ → PowerSeries F)
    (h : ∀ i, Branch (b i) β (y i)) (v : Fin (k+1) → Fin (k+1) → σ → Gr (Fin (k+1)) F)
    (eq : ∀ i j, i < j → ∀ a, v i j a - bil β (fun s => tag i (y i s)) (v i j) a -
      bil β (v i j) (fun s => tag j (y j s)) a =
        if j.val = i.val + 1 then algebraMap F _ (c i a)*X else
          ∑ r ∈ Ioo i j, bil β (v i r) (v r j) a)
    (l : σ → F) (out : Gr (Fin (k+1)) F)
    (e : out = ∑ s, algebraMap F _ (l s) * v 0 (Fin.last k) s) (nz : out ≠ 0) :
    ∃ n ≤ k + 2^(Fintype.card σ-1) * (Fintype.card σ * (k+1).choose 2 - (2*k-1)),
      coeff n out ≠ 0 := by
  have ex : Nonempty σ := by
    by_contra! empty
    exact nz (by rw [e]; simp)
  let D := ∏ t ∈ intervals 0 (Fin.last k), evalG y (pencil β t.1 t.2).det
  have d0 : D ≠ 0 := by
    have e0 : constantCoeff D = 1 := by
      unfold D
      rw [map_prod]
      exact prod_eq_one fun t _ => pencil_unit β y (fun i => (h i).zero) _ _
    intro bad
    rw [bad,map_zero] at e0
    exact zero_ne_one e0
  have clr (s : σ) : Cleared (evalG y) X D k (2*k-1) (Fintype.card σ * (k+1).choose 2)
      (v 0 (Fin.last k) s) := by
    have t := interval_clear (evalG y) X (pencil β) (pencil_affine β) β c v
      (fun i j ij a => by rw [pencil_eval,eq i j ij]) 0 (Fin.last k) hk s
    rw [interval_count,Nat.mul_comm _ (Fintype.card σ),Fin.val_last,Fin.val_zero,Nat.sub_zero] at t
    exact t
  have clear : Cleared (evalG y) X D k (2*k-1) (Fintype.card σ * (k+1).choose 2) out := by
    rw [e]
    obtain ⟨_,bd,_⟩ := clr (Classical.choice ex)
    exact Cleared.sum _ _ (by omega) fun s _ => (clr s).scale _
  obtain ⟨P,deg,hP⟩ := clear
  have non : evalG y P ≠ 0 := fun he => mul_ne_zero d0 nz (by rw [hP,he,zero_mul])
  obtain ⟨n,bound,ne⟩ := evalG_cutoff h P _ (Nat.le_sub_of_add_le deg) non
  by_contra! van
  apply ne
  rw [← coeff_mul_X_pow _ k,← hP,coeff_mul]
  apply sum_eq_zero
  intro a ha
  have := mem_antidiagonal.mp ha
  rw [van _ (by omega),mul_zero]

end
end Woca.Gap
