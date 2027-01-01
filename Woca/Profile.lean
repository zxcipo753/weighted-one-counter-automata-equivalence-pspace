module
public import Woca.Substitution

@[expose] public section

namespace Woca.Gap
open PowerSeries Finset OrderBound
noncomputable section
variable {A Q D σ F : Type*} [Field F] [Fintype σ]

theorem bil_unique {R : Type*} [CommRing R] [Algebra F R] (β : σ → σ → σ → F)
    (u v : σ → PowerSeries R) (z : σ → PowerSeries R)
    (hu : ∀ a, constantCoeff (u a) = 0) (hv : ∀ a, constantCoeff (v a) = 0)
    (eu : ∀ a, u a = z a + bil β u u a) (ev : ∀ a, v a = z a + bil β v v a) : u = v := by
  have div : ∀ n : ℕ, ∀ a, X^n ∣ u a - v a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      rw [eu a,ev a,add_sub_add_left_eq_sub,bil,bil,← sum_sub_distrib,pow_succ]
      apply Finset.dvd_sum
      intro i _
      rw [← sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      rw [← mul_sub,show u i*u j - v i*v j = (u i-v i)*u j + (u j-v j)*v i by ring]
      exact dvd_mul_of_dvd_right (dvd_add (mul_dvd_mul (ih i) (X_dvd_iff.mpr (hu j)))
        (mul_dvd_mul (ih j) (X_dvd_iff.mpr (hv i)))) _
  funext a
  apply PowerSeries.ext
  intro n
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (X_pow_dvd_iff.mp (div (n+1) a) _ (by omega)))

theorem tagged_branch {I : Type*} (i : I) {β : σ → σ → σ → F} {b : σ → F}
    {y : σ → PowerSeries F} (h : Branch b β y) (a : σ) :
    tag i (y a) = C (MvPolynomial.C (b a)*MvPolynomial.X i)*X +
      bil β (fun s => tag i (y s)) (fun s => tag i (y s)) a := by
  conv => lhs; rw [h.eq]
  rw [map_add,map_mul,tag_C,tag_X,map_mul,mul_assoc]
  simp only [quad,bil,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    algebraMap_apply,tag_C,MvPolynomial.algebraMap_eq]
  rfl

variable {k : ℕ} [Fintype D] [DecidableEq D] [Fintype A] [Fintype Q]
variable {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}
variable (T M : Fin (k+1) → A → Matrix D D F)

theorem block_diag (sys : Proper b β Y) (i : Fin (k+1)) :
    blocks Y (bidiag T M) i i = fun s => tag i (diagonal (T i) Y s) := by
  have h := diagonal_branch sys (T i)
  apply bil_unique (multiply β) _ _
    (fun s => C (MvPolynomial.C (test (T i) (letters b s.1) s.2.1 s.2.2)*MvPolynomial.X i)*X)
  · intro s
    rw [← coeff_zero_eq_constantCoeff,blocks,slot_coeff,coeff_zero_eq_constantCoeff,sys.zero,
      map_zero,Matrix.zero_apply]
  · intro s
    rw [← coeff_zero_eq_constantCoeff,tag,RingHom.comp_apply,coeff_rescale,coeff_map,
      coeff_zero_eq_constantCoeff,h.zero,map_zero,mul_zero]
  · intro s
    rw [block_interval sys T M i i s,Icc_self,sum_singleton]
    congr 3
    simp only [test,letters,map_sum,MonoidAlgebra.lift_single,FreeMonoid.lift_eval_of,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,bidiag,Matrix.of_apply,ite_eq_left,
      map_mul,Finset.sum_mul,mul_assoc]
  exact tagged_branch i h

def mark (b : A → Q → F) (i : Fin (k+1)) (s : Coord Q D) :=
  ∑ a, b a s.1 * M i a s.2.1 s.2.2

theorem recurrence (sys : Proper b β Y) (i j : Fin (k+1)) (ij : i < j) (z : Coord Q D) :
    let v := blocks Y (bidiag T M)
    v i j z - bil (multiply β) (fun s => tag i (diagonal (T i) Y s)) (v i j) z -
      bil (multiply β) (v i j) (fun s => tag j (diagonal (T j) Y s)) z =
      if j.val = i.val+1 then algebraMap F _ (mark M b i z)*X else
        ∑ r ∈ Ioo i j, bil (multiply β) (v i r) (v r j) z := by
  intro v
  rw [← block_diag T M sys i,← block_diag T M sys j]
  unfold v
  conv => lhs; lhs; lhs; rw [block_interval sys T M i j z]
  rw [Icc_eq_cons_Ioc ij.le,sum_cons,Ioc_eq_cons_Ioo ij,sum_cons,
    show ∀ x y w t : Gr (Fin (k+1)) F, x+(y+(w+t))-y-w = x+t from fun _ _ _ _ => by ring]
  split
  · rename_i h
    have e : Ioo i j = ∅ := by ext x; simp; omega
    rw [e,sum_empty,add_zero]
    simp only [bidiag,Matrix.of_apply,ite_eq_right ij.ne,ite_eq_left h,mark,
      algebraMap_apply,MvPolynomial.algebraMap_eq,map_sum,map_mul]
  · rename_i h
    simp [bidiag,ij.ne,h]

/-- The scalar combination of the (0,k) profile. Degree n of X aggregates
word length n, without identifying monomials in distinct gap tags. -/
def markedProfile (Y : Q → PowerSeries (Words A F)) (l : Q → F) (μ : D → D → F) :=
  ∑ u, ∑ v, μ u v • slot (bidiag T M) 0 (Fin.last k) u v (output Y l)

omit [Fintype A] in
theorem marked_coeff (l : Q → F) (μ : D → D → F) (n : ℕ) :
    coeff n (markedProfile T M Y l μ) = ∑ u, ∑ v, μ u v •
      substitute (bidiag T M) (coeff n (output Y l)) (0,u) (Fin.last k,v) := by
  simp only [markedProfile,map_sum,coeff_smul,slot_coeff]

omit [Fintype A] in
theorem marked_eq (l : Q → F) (μ : D → D → F) :
    markedProfile T M Y l μ = ∑ s : Coord Q D, algebraMap F _ (l s.1 * μ s.2.1 s.2.2) *
      blocks Y (bidiag T M) 0 (Fin.last k) s := by
  simp only [markedProfile,output,map_sum,map_smul,smul_sum,smul_smul,blocks,Coord,
    Fintype.sum_prod_type,← Algebra.smul_def]
  rw [sum_comm (f := fun (q : Q) (u : D) => _)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro v _
  rw [mul_comm]

theorem positive_gap (sys : Proper b β Y) (hk : 0 < k) (l : Q → F) (μ : D → D → F)
    (nz : markedProfile T M Y l μ ≠ 0) :
    let h := Fintype.card Q * Fintype.card D ^ 2
    ∃ n ≤ k + 2^(h-1)*(h*(k+1).choose 2 - (2*k-1)), coeff n (markedProfile T M Y l μ) ≠ 0 := by
  classical
  have t := interval_cutoff hk (multiply β) _ (mark M b) _ (fun i => diagonal_branch sys (T i))
    (blocks Y (bidiag T M)) (recurrence T M sys) _ _ (marked_eq T M l μ) nz
  simpa only [Coord,Fintype.card_prod,sq] using t

end
end Woca.Gap
