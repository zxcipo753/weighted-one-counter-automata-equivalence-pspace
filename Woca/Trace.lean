module
public import Woca.Coeff

@[expose] public section
namespace Woca.Gap
open FreeMonoid Finset
noncomputable section
variable {A D F : Type*} [Field F] [Fintype D] [DecidableEq D] [DecidableEq A]
variable {k : ℕ}

/-- At a fixed gap length we require a single prescribed continuation from the
current state. Other gap lengths are immaterial. -/
inductive Trace (T M : Fin (k+1) → A → Matrix D D F) (endpt : D) :
    Fin (k+1) → D → List A → (Fin (k+1) →₀ ℕ) → Prop
  | stop : Trace T M endpt (Fin.last k) endpt [] 0
  | stay {i u v w d} (a : A)
      (step : ∀ x y, T i x u y = if x = a ∧ y = v then 1 else 0)
      (tail : Trace T M endpt i v w d) :
      Trace T M endpt i u (a::w) (Finsupp.single i 1+d)
  | mark {i j u v w d} (a : A) (next : j.val = i.val+1)
      (step : ∀ x y, M i x u y = if x = a ∧ y = v then 1 else 0)
      (tail : Trace T M endpt j v w d) : Trace T M endpt i u (a::w) d

variable (T M : Fin (k+1) → A → Matrix D D F)

def walk (i : Fin (k+1)) (u v : D) (w : List A) :=
  FreeMonoid.lift (bidiag T M) (ofList w) (i,u) (Fin.last k,v)

omit [DecidableEq A] in
theorem walk_cons (i : Fin (k+1)) (u v : D) (a : A) (w : List A) :
    walk T M i u v (a::w) = ∑ r : Fin (k+1), ∑ s : D,
      bidiag T M a (i,u) (r,s) * walk T M r s v w := by
  rw [walk,ofList_cons,map_mul,FreeMonoid.lift_eval_of,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] in
theorem walk_past (j i : Fin (k+1)) (ji : j < i) (u v : D) (w : List A)
    (d : Fin (k+1) →₀ ℕ) (pos : d j ≠ 0) : (walk T M i u v w).coeff d = 0 := by
  induction w generalizing i u d with
  | nil =>
    have hn : (0 : Fin (k+1) →₀ ℕ) ≠ d := fun e => pos (by rw [← e]; rfl)
    rw [walk,ofList_nil,map_one,Matrix.one_apply]
    split <;> simp [MvPolynomial.coeff_one,hn]
  | cons a w ih =>
    rw [walk_cons,MvPolynomial.coeff_sum]
    apply sum_eq_zero
    intro r _
    rw [MvPolynomial.coeff_sum]
    apply sum_eq_zero
    intro s _
    simp only [bidiag,Matrix.of_apply]
    split
    · rename_i e
      subst r
      rw [mul_assoc,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_mul']
      split
      · rw [ih _ ji _ _ (by simp [Finsupp.tsub_apply,ji.ne',pos]),mul_zero]
      rw [mul_zero]
    split
    · rw [MvPolynomial.coeff_C_mul,ih _ (by omega) _ _ pos,mul_zero]
    simp

variable {T M} {endpt u : D} {i : Fin (k+1)} {w : List A} {d : Fin (k+1) →₀ ℕ}

omit [Fintype D] in
theorem Trace.past (tr : Trace T M endpt i u w d) (r : Fin (k+1)) (lt : r < i) : d r = 0 := by
  induction tr with
  | stop => rfl
  | stay a _ _ ih => simp [ih lt,lt.ne']
  | mark a _ _ _ ih => exact ih (by omega)

set_option maxHeartbeats 600000 in
theorem Trace.correct (tr : Trace T M endpt i u w d) (x : List A) :
    (walk T M i u endpt x).coeff d = if x = w then 1 else 0 := by
  induction tr generalizing x with
  | stop =>
    cases x with
    | nil => simp [walk]
    | cons a x =>
      rw [walk_cons,MvPolynomial.coeff_sum,ite_eq_right (by simp)]
      apply sum_eq_zero
      intro r _
      rw [MvPolynomial.coeff_sum]
      apply sum_eq_zero
      intro s _
      by_cases he : Fin.last k = r
      · subst r
        simp only [bidiag,Matrix.of_apply,ite_eq_left,mul_assoc,MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_mul']
        simp
      simp [bidiag,he,show r.val ≠ k+1 by omega]
  | @stay i u v w d a step _ ih =>
    cases x with
    | nil =>
      have ne : (0 : Fin (k+1) →₀ ℕ) ≠ Finsupp.single i 1+d := by
        intro he
        have h := congrArg (fun f : Fin (k+1) →₀ ℕ => f i) he
        simp at h; omega
      rw [walk,ofList_nil,map_one,Matrix.one_apply]
      split <;> simp [MvPolynomial.coeff_one,ne]
    | cons b x =>
      rw [walk_cons,MvPolynomial.coeff_sum,sum_eq_single_of_mem i (mem_univ _)]
      · rw [MvPolynomial.coeff_sum]
        simp only [bidiag,Matrix.of_apply,ite_eq_left,step,mul_assoc,MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_mul]
        by_cases h : b = a
        · subst b; simp [ite_mul,ih]
        simp [h]
      intro r _ hr
      rw [MvPolynomial.coeff_sum]
      apply sum_eq_zero
      intro s _
      simp only [bidiag,Matrix.of_apply,ite_eq_right (Ne.symm hr)]
      split
      · rw [MvPolynomial.coeff_C_mul,walk_past T M i r (by omega) _ _ _ _ (by simp),mul_zero]
      simp
  | @mark i j u v w d a next step tail ih =>
    have les : i < j := by omega
    have dz := tail.past i les
    cases x with
    | nil => simp [walk,show i ≠ Fin.last k by intro e; subst i; simp at next; omega]
    | cons b x =>
      rw [walk_cons,MvPolynomial.coeff_sum,sum_eq_single_of_mem j (mem_univ _)]
      · rw [MvPolynomial.coeff_sum]
        simp only [bidiag,Matrix.of_apply,ite_eq_right les.ne,ite_eq_left next,step,
          MvPolynomial.coeff_C_mul]
        by_cases h : b = a
        · subst b; simp [ite_mul,ih]
        simp [h]
      intro r _ hr
      rw [MvPolynomial.coeff_sum]
      apply sum_eq_zero
      intro s _
      simp only [bidiag,Matrix.of_apply,ite_eq_right (show r.val ≠ i.val+1 by omega)]
      split
      · rw [mul_assoc,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_mul']
        simp [Finsupp.mem_support_iff,dz]
      simp

theorem Trace.extract (tr : Trace T M endpt i u w d) (P : Words A F) :
    (substitute (bidiag T M) P (i,u) (Fin.last k,endpt)).coeff d = P.coeff (ofList w) := by
  classical
  induction P using MonoidAlgebra.induction_on with
  | of x =>
    rw [substitute,MonoidAlgebra.lift_of,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have h := tr.correct (toList x)
    rw [walk,ofList_toList] at h
    rw [h]
    simp [← FreeMonoid.toList.injective.eq_iff]
  | add x y hx hy => simp [hx,hy]
  | smul c p hp => simp [hp]

end
end Woca.Gap
