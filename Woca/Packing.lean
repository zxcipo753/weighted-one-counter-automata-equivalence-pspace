module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace Woca.OrderBound
open Finset Module MvPolynomial
noncomputable section

theorem exponential_wins (C h : ℕ) : ∃ m : ℕ, (m*C+1)^h < 2^m := by
  have sq : ∀ n : ℕ, (n+4)^2 ≤ 2^(n+4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+4=n+4+1 by omega, pow_succ 2]
      nlinarith only [ih,Nat.zero_le n,sq_nonneg n]
  let k := h+C+h+4
  have cap : (k+C+1)*h < 2^k := by
    apply lt_of_lt_of_le _ (sq (h+C+h))
    unfold k
    nlinarith
  refine ⟨2^k,lt_of_le_of_lt (b := (2^(k+C+1))^h) (Nat.pow_le_pow_left ?_ h) ?_⟩
  · rw [pow_succ 2 (k+C),pow_add 2 k C]
    have hh := Nat.lt_two_pow_self (n := C)
    have := Nat.two_pow_pos k
    nlinarith
  · rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) cap

theorem growth (W : ℕ → ℕ) (D s C h : ℕ) (pos : 0 < D) (start : 1 ≤ W 0)
    (upper : ∀ n, W n ≤ (n+1)^h) (step : ∀ n, s*W n ≤ D*W (n+C)) : s ≤ D := by
  by_contra! lt
  have inc (n : ℕ) : D*W n + W n ≤ D*W (n+C) := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ lt).trans (step n)
  have many (n k : ℕ) : D*W n + k*W n ≤ D*W (n+k*C) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ge := Nat.le_of_mul_le_mul_left
        ((Nat.le_add_right (D*W n) (k*W n)).trans ih) pos
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc n]
      have := inc (n+k*C)
      omega
  have growing (k : ℕ) : 2^k ≤ W (k*(D*C)) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [pow_succ,Nat.succ_mul]
      have ha := many (k*(D*C)) D
      rw [← Nat.mul_add] at ha
      have := Nat.le_of_mul_le_mul_left ha pos
      omega
  obtain ⟨m,hm⟩ := exponential_wins (D*C) h
  exact hm.not_ge ((growing m).trans (upper _))

variable {σ F : Type*} [Fintype σ] [Field F]

def Index (d : σ → ℕ) (n : ℕ) := {a : σ → ℕ // ∑ i, a i * d i ≤ n}

variable {d : σ → ℕ}
def intoBox (pos : ∀ i, 0 < d i) (n : ℕ) (a : Index d n) : σ → Fin (n+1) :=
  fun i => ⟨a.val i,Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (pos i)).trans
    ((single_le_sum (f := fun i => a.val i*d i) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      a.property))⟩

theorem box_inj (pos : ∀ i, 0 < d i) (n : ℕ) : Function.Injective (intoBox pos n) :=
  fun _ _ he => Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))

@[instance_reducible] def indexType (pos : ∀ i, 0 < d i) (n : ℕ) : Fintype (Index d n) := by
  classical
  have := Finite.of_injective _ (box_inj pos n)
  exact Fintype.ofFinite _

def count (pos : ∀ i, 0 < d i) (n : ℕ) := @Fintype.card _ (indexType pos n)

/-- Group ordinary monomials by coordinatewise Euclidean division. -/
theorem capacity (pos : ∀ i, 0 < d i) (n : ℕ) :
    finrank F (restrictTotalDegree σ F n) ≤ (∏ i, d i)*count pos n := by
  classical
  let := indexType pos n
  let S := {a : σ →₀ ℕ | a.sum (fun _ e => e) ≤ n}
  let encode : S → (∀ i, Fin (d i)) × Index d n := fun a =>
    (fun i => ⟨a.val i % d i,Nat.mod_lt _ (pos i)⟩,
     ⟨fun i => a.val i / d i, by
       have h : a.val.sum (fun _ e => e) ≤ n := a.property
       rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
       exact le_trans (sum_le_sum fun i _ => Nat.div_mul_le_self _ _) h⟩)
  have inj : Function.Injective encode := by
    intro a b he
    apply Subtype.ext
    ext i
    have hm : a.val i % d i = b.val i % d i :=
      congrArg Fin.val (congrFun (congrArg Prod.fst he) i)
    have hd : a.val i / d i = b.val i / d i :=
      congrFun (congrArg (fun x => x.2.val) he) i
    exact (Nat.mod_add_div _ (d i)).symm.trans (by rw [hm,hd,Nat.mod_add_div])
  have := Finite.of_injective _ inj
  let := Fintype.ofFinite S
  rw [restrictTotalDegree,finrank_eq_card_basis (basisRestrictSupport F S)]
  simpa [Fintype.card_pi,count] using Fintype.card_le_of_injective _ inj

omit [Fintype σ] in
theorem degree_prod (s : Finset σ) (f : σ → MvPolynomial σ F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

def packet (g : σ → MvPolynomial σ F) (R : MvPolynomial σ F)
    (a : σ → ℕ) (j : ℕ) := (∏ i, (g i)^(a i)) * R^j

theorem packing (pos : ∀ i, 0 < d i) (g : σ → MvPolynomial σ F)
    (deg : ∀ i, (g i).totalDegree ≤ d i) (R : MvPolynomial σ F) (s : ℕ)
    (ind : LinearIndependent F (fun z : (σ → ℕ) × Fin s => packet g R z.1 z.2)) :
    s ≤ ∏ i, d i := by
  classical
  apply growth (count pos) _ _ (s*R.totalDegree) (Fintype.card σ)
    (prod_pos fun i _ => pos i)
  · let := indexType pos 0
    exact Fintype.card_pos_iff.mpr ⟨⟨fun _ => 0,by simp⟩⟩
  · intro n
    let := indexType pos n
    simpa [count] using Fintype.card_le_of_injective _ (box_inj pos n)
  intro n
  let := indexType pos n
  let V := restrictTotalDegree σ F (n + s*R.totalDegree)
  let f : Fin s × Index d n → V := fun z => ⟨packet g R z.2.val z.1, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply (degree_prod _ _).trans
      refine le_trans (sum_le_sum ?_) z.2.property
      intro i _
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (deg i))
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ z.1.isLt.le)⟩
  have h : LinearIndependent F f := by
    apply LinearIndependent.of_comp V.subtype
    exact ind.comp (fun z : Fin s × Index d n => (z.2.val,z.1))
      (by
        intro a b he
        exact Prod.ext (congrArg Prod.snd he) (Subtype.ext (congrArg Prod.fst he)))
  refine le_trans ?_ (capacity (F := F) pos _)
  simpa [count] using h.fintype_card_le_finrank

end
end Woca.OrderBound
