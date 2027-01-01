module
public import Woca.Exact

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries
variable {A Q E F : Type*} [Field F] [Fintype E]
variable (B : Machine (Option A) Q E F)
open scoped Classical

def accum (t : ℕ) (w : List A) : Test Q F :=
  ∑ n ∈ range (t+1), B.exactRun n w B.finish

theorem accum_step (t : ℕ) (w : List A) (q : Q) (h : ℕ) :
    B.accum (t+1) w q h = (if w = [] then B.finish q h else 0) +
      B.run [none] (B.accum t w) q h + (match w with
        | [] => 0
        | a::x => B.run [some a] (B.accum t x) q h) := by
  unfold accum
  rw [sum_range_succ']
  cases w <;> simp only [exactRun,LinearMap.id_apply,LinearMap.comp_apply,
    LinearMap.add_apply,LinearMap.zero_apply,Pi.add_apply,Pi.zero_apply,ite_true,
    List.cons_ne_nil,ite_false,sum_add_distrib,map_sum,Finset.sum_apply] <;> abel

theorem accum_eq (t : ℕ) (w : List A) (q : Q) (h : ℕ) :
    B.accum t w q h = B.bounded t w q h := by
  induction t generalizing w q h with
  | zero => cases w <;> simp [accum,bounded,stopValue,exactRun,finish]
  | succ t ih =>
    rw [accum_step,bounded,add_assoc]
    congr 1
    cases w with
    | nil =>
      rw [run_cons,sum_filter,add_zero]
      apply sum_congr rfl
      intro e _
      cases a : B.letter e <;>
        simp [enabled,fires,consume,a,run,ih,smul_eq_mul]
    | cons a w =>
      simp only [run_cons,sum_filter,← sum_add_distrib]
      simp only [run,LinearMap.id_apply]
      apply sum_congr rfl
      intro e _
      cases he : B.letter e with
      | none => simp [enabled,fires,consume,he,ih,smul_eq_mul]
      | some b =>
        by_cases hb : b = a
        · subst b; simp [enabled,fires,consume,he,ih,smul_eq_mul]
        simp [enabled,he,fires,consume,hb,Ne.symm hb]

variable [Fintype Q]

theorem partial_total (t : ℕ) (w : List A) :
    ∑ n ∈ range (t+1), coeff n (B.post w B.finish) = B.boundedValue t w := by
  have e : B.accum t w = fun q h => B.bounded t w q h := funext fun q => funext (B.accum_eq t w q)
  simp only [post_coeff,← map_sum]
  change B.start (B.accum t w) = _
  rw [e,start_sum]
  simp [boundedValue]

def totalPoly (w : List A) : Polynomial F :=
  ∑ n ∈ range (fuel (Fintype.card Q) w.length + 1),
      Polynomial.monomial n (coeff n (B.post w B.finish))

theorem specialize_total (h : B.FiniteSuccess) (w : List A) :
    (B.totalPoly w).eval 1 = B.silentValue w := by
  simp only [totalPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one,
    partial_total]
  exact B.evalSilent_correct h w

theorem series_total (h : B.FiniteSuccess) (w : List A) :
    (B.totalPoly w : PowerSeries F) = B.post w B.finish := by
  let k := fuel (Fintype.card Q) w.length
  have eq (t : ℕ) (le : k ≤ t) :
      ∑ n ∈ range (t+1), coeff n (B.post w B.finish) = B.silentValue w := by
    rw [partial_total]
    exact B.bounded_correct h w le_rfl le_rfl le
  ext n
  rw [Polynomial.coeff_coe,totalPoly,Polynomial.finsetSum_coeff]
  change ∑ j ∈ range (k+1), _ = _
  by_cases hn : n ≤ k
  · rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simp
    intro j _ ne
    simp [Polynomial.coeff_monomial,ne]
  rw [sum_eq_zero]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have he := eq (t+1) (by omega)
    rw [sum_range_succ,eq t (by omega),add_eq_left] at he
    exact he.symm
  intro i hi
  simp [Polynomial.coeff_monomial,show i ≠ n by have := mem_range.mp hi; omega]

end
end Woca.Machine
