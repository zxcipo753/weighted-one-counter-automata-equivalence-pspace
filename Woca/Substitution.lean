module
public import Woca.Pencil
public import Woca.Gap

@[expose] public section

namespace Woca.Gap
open PowerSeries Finset
noncomputable section
variable {A Q D I F : Type*} [Field F] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

abbrev TestSpace (I D F : Type*) [Field F] := Matrix (I × D) (I × D) (MvPolynomial I F)

def substitute (T : A → TestSpace I D F) : Words A F →ₐ[F] TestSpace I D F :=
  MonoidAlgebra.lift _ _ _ (FreeMonoid.lift T)

def slot (T : A → TestSpace I D F) (i j : I) (u v : D) :
    PowerSeries (Words A F) →ₗ[F] Gr I F where
  toFun W := mk fun n => substitute T (coeff n W) (i,u) (j,v)
  map_add' W Z := by apply PowerSeries.ext; intro n; simp
  map_smul' c W := by apply PowerSeries.ext; intro n; simp

theorem slot_coeff (T : A → TestSpace I D F) (i j : I) (u v : D)
    (W : PowerSeries (Words A F)) (n : ℕ) :
    coeff n (slot T i j u v W) = substitute T (coeff n W) (i,u) (j,v) := by
  simp [slot]

theorem slot_product (T : A → TestSpace I D F) (i j : I) (u v : D)
    (W Z : PowerSeries (Words A F)) :
    slot T i j u v (W*Z) = ∑ r, ∑ d, slot T i r u d W * slot T r j d v Z := by
  apply PowerSeries.ext
  intro n
  simp only [slot_coeff,coeff_mul,map_sum,map_mul,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem slot_letter [Fintype A] (T : A → TestSpace I D F) (i j : I) (u v : D)
    (b : A → Q → F) (q : Q) :
    slot T i j u v (C (letters b q)*X) = C (∑ a, MvPolynomial.C (b a q)*T a (i,u) (j,v))*X := by
  apply PowerSeries.ext
  intro n
  rw [slot_coeff,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X]
  split
  · simp only [mul_one,letters,substitute,map_sum,MonoidAlgebra.lift_single,FreeMonoid.lift_eval_of,
      Matrix.sum_apply,Matrix.smul_apply]
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  simp

def blocks (Y : Q → PowerSeries (Words A F)) (T : A → TestSpace I D F) (i j : I)
    (z : Coord Q D) := slot T i j z.2.1 z.2.2 (Y z.1)

variable [Fintype Q]
omit [Fintype I] [DecidableEq I] in
set_option maxHeartbeats 800000 in
theorem flatten_pair (β : Q → Q → Q → F) (x y : Coord Q D → Gr I F) (z : Coord Q D) :
    bil (multiply β) x y z =
      ∑ p, ∑ q, β z.1 p q • (∑ d, x (p,z.2.1,d)*y (q,d,z.2.2)) := by
  simp only [bil,Coord,Fintype.sum_prod_type,multiply]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single z.2.1]
  · simp only [ite_eq_left,smul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single z.2.2]
      · simp [Algebra.smul_def]
      · intro v _ hv; simp [hv]
      · simp
    · intro u _ hu; simp [hu]
    · simp
  · intro u _ hu; simp [hu]
  · simp

variable [Fintype A] {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}

theorem block_eq (sys : Proper b β Y) (T : A → TestSpace I D F) (i j : I) (z : Coord Q D) :
    blocks Y T i j z = C (∑ a, MvPolynomial.C (b a z.1)*T a (i,z.2.1) (j,z.2.2))*X +
      ∑ r, bil (multiply β) (blocks Y T i r) (blocks Y T r j) z := by
  conv => lhs; unfold blocks; rw [sys.eq]
  rw [map_add,slot_letter]
  congr 1
  simp only [map_sum,map_smul,slot_product,flatten_pair,smul_sum,blocks]
  rw [sum_comm (s := univ) (t := univ) (f := fun (r : I) (p : Q) => _)]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]

variable {k : ℕ}
/-- Gap tags multiply diagonal transitions only. All transitions, including the
superdiagonal marks, receive a length unit from the homogeneous input series. -/
def bidiag (T M : Fin (k+1) → A → Matrix D D F) (a : A) : TestSpace (Fin (k+1)) D F :=
  Matrix.of fun x y => if x.1 = y.1 then MvPolynomial.C (T x.1 a x.2 y.2)*MvPolynomial.X x.1
    else if y.1.val = x.1.val+1 then MvPolynomial.C (M x.1 a x.2 y.2) else 0

omit [Fintype A] [Fintype Q] in
theorem upper (T M : Fin (k+1) → A → Matrix D D F) (W : Words A F)
    (i j : Fin (k+1)) (ji : j < i) (u v : D) : substitute (bidiag T M) W (i,u) (j,v) = 0 := by
  induction W using MonoidAlgebra.induction_on generalizing i u with
  | add x y hx hy => rw [map_add,Matrix.add_apply,hx i ji,hy i ji,add_zero]
  | smul r x hx => rw [map_smul,Matrix.smul_apply,hx i ji,smul_zero]
  | of w =>
    rw [substitute,MonoidAlgebra.lift_of]
    induction w using FreeMonoid.inductionOn' generalizing i u with
    | one => simp [ji.ne']
    | of_mul a w ih =>
      rw [map_mul,FreeMonoid.lift_eval_of,Matrix.mul_apply]
      apply sum_eq_zero
      rintro ⟨r,d⟩ _
      by_cases jr : j < r
      · rw [ih _ jr,mul_zero]
      simp [bidiag,show i ≠ r by omega,show r.val ≠ i.val+1 by omega]

theorem block_interval (sys : Proper b β Y) (T M : Fin (k+1) → A → Matrix D D F)
    (i j : Fin (k+1)) (z : Coord Q D) :
    let B := bidiag T M
    blocks Y B i j z = C (∑ a, MvPolynomial.C (b a z.1)*B a (i,z.2.1) (j,z.2.2))*X +
      ∑ r ∈ Icc i j, bil (multiply β) (blocks Y B i r) (blocks Y B r j) z := by
  intro B
  rw [block_eq sys]
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro r _ hr
  have vanish (p q : Fin (k+1)) (lt : q < p) (s : Coord Q D) : blocks Y B p q s = 0 := by
    apply PowerSeries.ext
    intro n
    rw [blocks,slot_coeff,upper _ _ _ _ _ lt,map_zero]
  simp only [mem_Icc] at hr
  by_cases h : r < i
  · simp [bil,vanish i r (by omega)]
  · simp [bil,vanish r j (by omega)]

end
end Woca.Gap
