module
public import Woca.Clear
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace Woca.Gap
open Finset Matrix
noncomputable section
variable {k : ℕ} {σ J F R : Type*} [Field F] [CommRing R] [Algebra F R]


def intervals (i j : Fin (k+1)) :=
  univ.filter fun t : Fin (k+1) × Fin (k+1) => i ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ j

theorem interval_mem {i j r s : Fin (k+1)} : (r,s) ∈ intervals i j ↔ i ≤ r ∧ r < s ∧ s ≤ j := by
  simp [intervals]

theorem interval_count (k : ℕ) : (intervals 0 (Fin.last k)).card = (k+1).choose 2 := by
  have eq (j : Fin (k+1)) : univ.filter (fun i : Fin (k+1) => 0 ≤ i ∧ i < j ∧ j ≤ Fin.last k) = Iio j := by
    ext; simp [Fin.le_last]
  rw [intervals,card_filter,Fintype.sum_prod_type,sum_comm]
  simp only [← card_filter,eq,Fin.card_Iio]
  exact (Fin.sum_univ_eq_sum_range id (k+1)).trans ((sum_range_id _).trans (Nat.choose_two_right _).symm)

theorem inside {i j r : Fin (k+1)} (ir : i < r) (rj : r < j) :
    Disjoint (intervals i r) (intervals r j) ∧
    (intervals i r ∪ intervals r j) ⊆ (intervals i j).erase (i,j) := by
  constructor
  · apply disjoint_left.mpr
    rintro ⟨u,v⟩ hu hv
    rw [interval_mem] at hu hv
    omega
  rintro ⟨u,v⟩ hu
  simp only [mem_union,interval_mem,mem_erase,ne_eq,Prod.mk.injEq] at hu ⊢
  omega

variable [Fintype σ] [DecidableEq σ]

def bil (β : σ → σ → σ → F) (u v : σ → R) (s : σ) :=
  ∑ a, ∑ b, algebraMap F R (β s a b) * (u a * v b)

omit [DecidableEq σ] in
theorem bil_clear {φ : MvPolynomial J F →ₐ[F] R} {z D E : R} {n m a b c d : ℕ}
    (β : σ → σ → σ → F) (u v : σ → R)
    (hu : ∀ i, Cleared φ z D n a c (u i)) (hv : ∀ i, Cleared φ z E m b d (v i)) (s : σ) :
    Cleared φ z (D*E) (n+m) (a+b) (c+d) (bil β u v s) := by
  have cap : a+b ≤ c+d := by
    obtain ⟨_,h,_⟩ := hu s
    obtain ⟨_,g,_⟩ := hv s
    omega
  apply Cleared.sum _ _ cap
  intro i _
  apply Cleared.sum _ _ cap
  intro j _
  exact ((hu i).mul (hv j)).scale _

/-- The common denominator includes all subintervals, not just intervals
actually used by a particular bracketing of the product. -/
theorem interval_clear (φ : MvPolynomial J F →ₐ[F] R) (z : R)
    (T : Fin (k+1) → Fin (k+1) → Matrix σ σ (MvPolynomial J F))
    (aff : ∀ i j a b, (T i j a b).totalDegree ≤ 1)
    (β : σ → σ → σ → F) (c : Fin (k+1) → σ → F) (v : Fin (k+1) → Fin (k+1) → σ → R)
    (eq : ∀ i j, i < j → ∀ a, (φ.mapMatrix (T i j)).mulVec (v i j) a =
      if j.val = i.val + 1 then algebraMap F R (c i a)*z else
        ∑ r ∈ Ioo i j, bil β (v i r) (v r j) a)
    (i j : Fin (k+1)) (ij : i < j) (a : σ) :
    Cleared φ z (∏ t ∈ intervals i j, φ (T t.1 t.2).det) (j.val-i.val)
      (2*(j.val-i.val)-1) ((intervals i j).card*Fintype.card σ) (v i j a) := by
  let δ := fun t : Fin (k+1) × Fin (k+1) => (T t.1 t.2).det
  have db (t) : (δ t).totalDegree ≤ Fintype.card σ := affine_det _ (aff _ _)
  let den := fun s : Finset (Fin (k+1) × Fin (k+1)) => ∏ t ∈ s, φ (δ t)
  let cap := fun s : Finset (Fin (k+1) × Fin (k+1)) => s.card*Fintype.card σ
  generalize en : j.val-i.val = n
  induction n using Nat.strong_induction_on generalizing i j a with
  | h n ih =>
    let u := (intervals i j).erase (i,j)
    have pos : 0 < n := by omega
    have mem : (i,j) ∈ intervals i j := interval_mem.mpr ⟨le_rfl,ij,le_rfl⟩
    have one : (intervals i j).card = u.card+1 := (card_erase_add_one mem).symm
    change Cleared φ z (den (intervals i j)) n _ _ _
    rw [show den (intervals i j) = φ (T i j).det * den u from (mul_prod_erase _ _ mem).symm,
      one,add_mul,one_mul,show 2*n-1 = 2*n-2+1 by omega]
    apply Cleared.solve _ (aff i j)
    intro s
    rw [eq i j ij s]
    split
    · have h : Cleared φ z (den ∅) n (2*n-2) (cap ∅) (algebraMap F R (c i s)*z) := by
        refine ⟨MvPolynomial.C (c i s),by simp [show n = 1 by omega],?_⟩
        rw [show φ (MvPolynomial.C (c i s)) = _ from φ.commutes _,show n = 1 by omega]
        simp [den]
      exact Cleared.pad ∅ u (empty_subset _) δ db h
    · have body (r : Fin (k+1)) (hr : r ∈ Ioo i j) :
          Cleared φ z (den u) n (2*n-2) (cap u) (bil β (v i r) (v r j) s) := by
        obtain ⟨ir,rj⟩ := mem_Ioo.mp hr
        obtain ⟨dj,sub⟩ := inside ir rj
        have h := bil_clear β (v i r) (v r j)
          (fun b => ih (r.val-i.val) (by omega) i r ir b rfl)
          (fun b => ih (j.val-r.val) (by omega) r j rj b rfl) s
        rw [← prod_union dj,show r.val-i.val+(j.val-r.val) = n by omega,
          show 2*(r.val-i.val)-1+(2*(j.val-r.val)-1) = 2*n-2 by omega,
          ← add_mul,← card_union_of_disjoint dj] at h
        exact Cleared.pad _ _ sub δ db h
      have space : 2*n-2 ≤ cap u := by
        obtain ⟨_,h,_⟩ := body ⟨i.val+1,by omega⟩ (mem_Ioo.mpr ⟨show i.val < i.val+1 by omega,show i.val+1 < j.val by omega⟩)
        omega
      exact Cleared.sum _ _ space body

end
end Woca.Gap
