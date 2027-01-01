module
public import Woca.Detection

@[expose] public section
namespace Woca.Gap
open FreeMonoid Finset PowerSeries
noncomputable section
variable {A Q D F : Type*} [Field F] [Fintype D] [DecidableEq D]
    {k : ℕ} (T M : Fin (k+1) → A → Matrix D D F)

theorem walk_length (i : Fin (k+1)) (u v : D) (w : List A) (d : Fin (k+1) →₀ ℕ)
    (bad : i.val+w.length ≠ k+Finsupp.degree d) : (walk T M i u v w).coeff d = 0 := by
  induction w generalizing i u d with
  | nil =>
    rw [walk,ofList_nil,map_one,Matrix.one_apply]
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hd : 0 ≠ d := by rintro rfl; simp at bad
      simp [MvPolynomial.coeff_one,hd]
    rfl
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
      · rename_i h
        have le : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
        have he := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
        rw [map_add,Finsupp.degree_single] at he
        rw [ih _ _ _ (by simp only [List.length_cons] at bad; omega),mul_zero]
      rw [mul_zero]
    split
    · rw [MvPolynomial.coeff_C_mul,ih _ _ _ (by simp only [List.length_cons] at bad; omega),mul_zero]
    simp

theorem homogeneous_entry {n : ℕ} {P : Words A F} (hp : Hom n P) (u v : D)
    (d : Fin (k+1) →₀ ℕ) (bad : n ≠ k+Finsupp.degree d) :
    (substitute (bidiag T M) P (0,u) (Fin.last k,v)).coeff d = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single P,Finsupp.sum,map_sum,Matrix.sum_apply,MvPolynomial.coeff_sum]
  apply sum_eq_zero
  intro x hx
  have e := hp x (Finsupp.mem_support_iff.mp hx)
  rw [substitute,MonoidAlgebra.lift_single,Matrix.smul_apply,MvPolynomial.coeff_smul]
  have h := walk_length T M 0 u v (toList x) d (by simpa [e] using bad)
  rw [walk,ofList_toList] at h
  rw [h,smul_zero]

variable [Fintype A] [Fintype Q]
    {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}

theorem profile_length (sys : Proper b β Y) (l : Q → F) (μ : D → D → F)
    (n : ℕ) (d : Fin (k+1) →₀ ℕ) (bad : n ≠ k + Finsupp.degree d) :
    (coeff n (markedProfile T M Y l μ)).coeff d = 0 := by
  have hp : Hom n (coeff n (output Y l)) := by
    rw [output,map_sum]
    apply hom_sum
    intro q _
    rw [coeff_smul]
    exact hom_smul (homogeneous sys n q) _
  rw [marked_coeff,MvPolynomial.coeff_sum]
  apply sum_eq_zero
  intro u _
  rw [MvPolynomial.coeff_sum]
  apply sum_eq_zero
  intro v _
  rw [MvPolynomial.coeff_smul,homogeneous_entry T M hp u v d bad,smul_zero]

/-- Coefficient array in the independent gap variables alone. -/
def gaps (Y : Q → PowerSeries (Words A F)) (l : Q → F) (μ : D → D → F)
    (d : Fin (k+1) →₀ ℕ) := (coeff (k+Finsupp.degree d) (markedProfile T M Y l μ)).coeff d

theorem gap_zero_iff (sys : Proper b β Y) (l : Q → F) (μ : D → D → F) :
    gaps T M Y l μ = 0 ↔ markedProfile T M Y l μ = 0 := by
  constructor
  · intro h
    apply PowerSeries.ext
    intro n
    apply MvPolynomial.ext
    intro d
    rw [map_zero,AddMonoidAlgebra.coeff_zero]
    by_cases e : n = k + Finsupp.degree d
    · rw [e]; exact congrFun h d
    exact profile_length T M sys l μ n d e
  intro h; funext d; simp [gaps,h]

theorem independent_gap_coeff (sys : Proper b β Y) (l : Q → F) (μ : D → D → F)
    (ne : gaps T M Y l μ ≠ 0) :
    ∃ d, k + Finsupp.degree d ≤ limit (Fintype.card Q * Fintype.card D ^ 2) k ∧
      gaps T M Y l μ d ≠ 0 := by
  obtain ⟨n,hn,g⟩ := independent_gap T M sys l μ (mt (gap_zero_iff T M sys l μ).mpr ne)
  by_contra! h
  apply g
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases e : n = k + Finsupp.degree d
  · rw [e] at hn ⊢; exact h d hn
  exact profile_length T M sys l μ n d e

end
end Woca.Gap
