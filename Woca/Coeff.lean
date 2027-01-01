module
public import Woca.Cutoff

@[expose] public section
namespace Woca.Gap
open PowerSeries Finset FreeMonoid
noncomputable section
variable {A F Q : Type*} [Field F]

def Hom (n : ℕ) (p : Words A F) := ∀ w, p.coeff w ≠ 0 → (toList w).length = n

theorem hom_sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Words A F}
    (h : ∀ i ∈ s, Hom n (f i)) : Hom n (∑ i ∈ s, f i) := by
  intro w nz
  by_contra he
  apply nz
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i hi => by_contra fun bad => he (h i hi w bad)

theorem hom_smul {n : ℕ} {p : Words A F} (h : Hom n p) (c : F) : Hom n (c • p) := by
  intro w nz
  apply h
  intro e
  exact nz (by simp [e])

theorem hom_mul {n m : ℕ} {p q : Words A F} (hp : Hom n p) (hq : Hom m q) :
    Hom (n+m) (p*q) := by
  classical
  intro w nz
  by_contra he
  apply nz
  rw [MonoidAlgebra.coeff_mul]
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  dsimp only
  split
  · rename_i e
    exact False.elim (he (by rw [← e,toList_mul,List.length_append,hp x (Finsupp.mem_support_iff.mp hx),
      hq y (Finsupp.mem_support_iff.mp hy)]))
  rfl

variable [Fintype A] [Fintype Q] {Y : Q → PowerSeries (Words A F)}
  {b : A → Q → F} {β : Q → Q → Q → F}

theorem homogeneous (sys : Proper b β Y) (n : ℕ) (q : Q) : Hom n (coeff n (Y q)) := by
  classical
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    conv => arg 2; rw [sys.eq]
    rw [map_add,coeff_C_mul,coeff_X,map_sum]
    have add {x y : Words A F} (hx : Hom n x) (hy : Hom n y) : Hom n (x+y) := by
      intro w nz
      by_contra he
      have e : x.coeff w = 0 := by_contra fun ne => he (hx w ne)
      have f : y.coeff w = 0 := by_contra fun ne => he (hy w ne)
      exact nz (by simp [e,f])
    apply add
    · split
      · rename_i e
        rw [e,mul_one]
        apply hom_sum
        intro a _ w nz
        rw [MonoidAlgebra.coeff_single,Finsupp.single_apply] at nz
        split at nz
        · rename_i ew; subst w; rfl
        contradiction
      simp [Hom]
    apply hom_sum
    intro i _
    rw [map_sum]
    apply hom_sum
    intro j _
    rw [coeff_smul,coeff_mul]
    apply hom_smul
    apply hom_sum
    rintro ⟨r,s⟩ hrs
    have e : r+s = n := mem_antidiagonal.mp hrs
    dsimp only
    by_cases hr : r = 0
    · simp [hr,coeff_zero_eq_constantCoeff,sys.zero,Hom]
    by_cases hs : s = 0
    · simp [hs,coeff_zero_eq_constantCoeff,sys.zero,Hom]
    rw [← e]
    exact hom_mul (ih r (by omega) i) (ih s (by omega) j)

def wordValue (Y : Q → PowerSeries (Words A F)) (l : Q → F) (w : List A) :=
  (coeff w.length (output Y l)).coeff (ofList w)

theorem through (sys : Proper b β Y) (l : Q → F) (n : ℕ) :
    coeff n (output Y l) = 0 ↔ ∀ w : List A, w.length = n → wordValue Y l w = 0 := by
  constructor
  · intro e w hw; simp [wordValue,hw,e]
  intro h
  have g : Hom n (coeff n (output Y l)) := by
    rw [output,map_sum]
    apply hom_sum
    intro q _
    rw [coeff_smul]
    exact hom_smul (homogeneous sys n q) _
  apply MonoidAlgebra.ext
  ext w
  by_contra ne
  have len := g w ne
  have hv := h (toList w) len
  rw [wordValue,len,ofList_toList] at hv
  exact ne hv

end
end Woca.Gap
