module
public import Woca.Branch
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace Woca.Gap
open PowerSeries Finset OrderBound
noncomputable section

abbrev Words (A F : Type*) [Field F] := MonoidAlgebra F (FreeMonoid A)

variable {A Q D F : Type*} [Field F] [Fintype A] [Fintype Q] [Fintype D] [DecidableEq D]

def letters (b : A → Q → F) (q : Q) : Words A F :=
  ∑ a, MonoidAlgebra.single (FreeMonoid.of a) (b a q)

/-- The coefficient in degree n is the finite noncommutative polynomial
of words of length n. Multiplication concatenates the free-monoid basis. -/
structure Proper (b : A → Q → F) (β : Q → Q → Q → F)
    (Y : Q → PowerSeries (Words A F)) : Prop where
  zero : ∀ q, constantCoeff (Y q) = 0
  eq : ∀ q, Y q = C (letters b q)*X + ∑ i, ∑ j, β q i j • (Y i * Y j)

def test (T : A → Matrix D D F) : Words A F →ₐ[F] Matrix D D F :=
  MonoidAlgebra.lift _ _ _ (FreeMonoid.lift T)

def entry (u v : D) : PowerSeries (Matrix D D F) →ₗ[F] PowerSeries F where
  toFun W := mk fun n => coeff n W u v
  map_add' W Z := by apply PowerSeries.ext; intro n; simp
  map_smul' c W := by apply PowerSeries.ext; intro n; simp

theorem entry_coeff (u v : D) (W : PowerSeries (Matrix D D F)) (n : ℕ) :
    coeff n (entry u v W) = coeff n W u v := coeff_mk n (fun m => coeff m W u v)

theorem entry_product (u v : D) (W Z : PowerSeries (Matrix D D F)) :
    entry u v (W*Z) = ∑ k, entry u k W * entry k v Z := by
  apply PowerSeries.ext
  intro n
  simp only [entry_coeff,coeff_mul,Matrix.sum_apply,Matrix.mul_apply,map_sum]
  rw [sum_comm]

theorem entry_linear (u v : D) (W : Matrix D D F) :
    entry u v (C W*X) = C (W u v)*X := by
  apply PowerSeries.ext
  intro n
  rw [entry_coeff,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X]
  split <;> simp

abbrev Coord (Q D : Type*) := Q × D × D

def diagonal (T : A → Matrix D D F) (Y : Q → PowerSeries (Words A F))
    (z : Coord Q D) := entry z.2.1 z.2.2 (mapAlgHom (test T) (Y z.1))

def multiply (β : Q → Q → Q → F) (z i j : Coord Q D) :=
  if i.2.1 = z.2.1 then
    if j.2.1 = i.2.2 then
      if j.2.2 = z.2.2 then β z.1 i.1 j.1 else 0
    else 0
  else 0

set_option maxHeartbeats 600000 in
theorem flattened (β : Q → Q → Q → F) (y : Coord Q D → PowerSeries F) (z : Coord Q D) :
    MvPolynomial.aeval y (quad (multiply β z)) =
      ∑ i, ∑ j, β z.1 i j • (∑ k, y (i,z.2.1,k)*y (j,k,z.2.2)) := by
  simp only [quad,map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Fintype.sum_prod_type,multiply]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single z.2.1]
  · simp only [ite_eq_left,smul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single z.2.2]
      · simp [Algebra.smul_def]
      · intro v _ hv; simp [hv]
      · simp
    · intro u _ hu; simp [hu]
    · simp
  · intro u _ hu; simp [hu]
  · simp

variable {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}

theorem diagonal_branch (sys : Proper b β Y) (T : A → Matrix D D F) :
    Branch (fun z : Coord Q D => test T (letters b z.1) z.2.1 z.2.2)
      (multiply β) (diagonal T Y) := by
  constructor
  · intro z
    rw [← coeff_zero_eq_constantCoeff,diagonal,entry_coeff,mapAlgHom_apply,coeff_map,
      coeff_zero_eq_constantCoeff,sys.zero,map_zero,Matrix.zero_apply]
  intro z
  conv => lhs; unfold diagonal; rw [sys.eq]
  rw [map_add,map_add,flattened]
  congr 1
  · rw [mapAlgHom_apply,map_mul,map_C,map_X,entry_linear]; rfl
  simp only [map_sum,map_smul,map_mul,entry_product,diagonal]

/-- A scalar test on all entries. Choosing weights λ(q)·μ(u,v)
recovers every scalar combination of the output profile. -/
def profile (T : A → Matrix D D F) (Y : Q → PowerSeries (Words A F))
    (c : Coord Q D → F) := ∑ z, C (c z)*diagonal T Y z

theorem gap_zero (sys : Proper b β Y) (T : A → Matrix D D F)
    (c : Coord Q D → F) (nz : profile T Y c ≠ 0) :
    ∃ n ≤ 2^(Fintype.card Q * (Fintype.card D)^2 - 1), coeff n (profile T Y c) ≠ 0 := by
  let P : MvPolynomial (Coord Q D) F := ∑ z, MvPolynomial.C (c z)*MvPolynomial.X z
  have eq : MvPolynomial.aeval (diagonal T Y) P = profile T Y c := by
    simp only [P,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,profile,
      algebraMap_apply]
    rfl
  have deg : P.totalDegree ≤ 1 := by
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    apply Submodule.sum_mem
    intro z _
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h := branch_order (diagonal_branch sys T) P 1 deg (eq ▸ nz)
  rw [eq] at h
  exact ⟨_,by simpa [Coord,sq] using h,coeff_order nz⟩

def output (Y : Q → PowerSeries (Words A F)) (l : Q → F) := ∑ q, l q • Y q

omit [Fintype A] in
theorem profile_coeff (T : A → Matrix D D F) (l : Q → F) (μ : D → D → F) (n : ℕ) :
    coeff n (profile T Y (fun z => l z.1 * μ z.2.1 z.2.2)) =
    ∑ u, ∑ v, μ u v * test T (coeff n (output Y l)) u v := by
  simp only [profile,diagonal,map_sum,coeff_C_mul,entry_coeff,mapAlgHom_apply,coeff_map,
    output,coeff_smul,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    Coord,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro q _
  ring_nf
  rfl

theorem gap_zero_vanish (sys : Proper b β Y) (T : A → Matrix D D F) (l : Q → F)
    (van : ∀ n ≤ 2^(Fintype.card Q * (Fintype.card D)^2 - 1), coeff n (output Y l) = 0)
    (μ : D → D → F) :
    profile T Y (fun z => l z.1 * μ z.2.1 z.2.2) = 0 := by
  by_contra nz
  obtain ⟨n,hn,ne⟩ := gap_zero sys T _ nz
  exact ne (by rw [profile_coeff,van n hn]; simp)

end
end Woca.Gap
