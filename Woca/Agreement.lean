module
public import Woca.Join
public import Woca.Quotient

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F}

omit [Fintype A] [Fintype Q] in
theorem outgoing_sum (B : Machine (Option A) Q E F) (a : Option A) (q : Q) (n : ℕ) (g : Test Q F) :
    B.run [a] g q n = ∑ e ∈ B.outgoing (decide (0<n)) q,
      if B.letter e = a then B.weight e * g (B.dst e) ((B.move e).next n) else 0 := by
  rw [run_cons,outgoing,sum_filter,sum_filter]
  apply sum_congr rfl
  intro e _
  simp only [run,LinearMap.id_apply,smul_eq_mul,enabled,legal,decide_eq_true_eq]
  split_ifs <;> grind

omit [Fintype E] [Fintype Q] [Fintype A] in
theorem read_scalar (w : List A) (c : F) : readWord w (c • (1 : WS A F)) =
    if w = [] then c else 0 := by
  cases w with
  | nil => simp [readWord]
  | cons => simp [read_one]

theorem Solves.rebuild_read (h : B.Solves Y) (k : ℕ) (w : List A) (q : Q) (n : ℕ) :
    readWord w (coeff k (rebuild Y n q)) = B.exactRun k w B.finish q n := by
  induction k generalizing q n w with
  | zero =>
    rw [h.rebuild_eq]
    simp only [coeff_zero_eq_constantCoeff,map_add,map_sum,map_mul,factor,constantCoeff_X,
      zero_mul,sum_const_zero,add_zero,constantCoeff_C,read_scalar]
    cases w <;> simp [exactRun]
  | succ k ih =>
    rw [h.rebuild_coeff,map_sum]
    cases w with
    | nil =>
      rw [exactRun,LinearMap.comp_apply,outgoing_sum]
      apply sum_congr rfl
      intro e _
      cases he : B.letter e with
      | none => simp [token,he,ih]
      | some a =>
        simp [token,he,readWord,coeff_zero_eq_constantCoeff,terminal]
    | cons a w =>
      rw [exactRun,LinearMap.add_apply,Pi.add_apply,Pi.add_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,outgoing_sum,outgoing_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      cases he : B.letter e with
      | none => simp [token,he,ih]
      | some b =>
        simp only [token,he,read_terminal,ih]
        by_cases hb : b = a
        · simp [hb]
        simp [hb,Ne.symm hb]

theorem Solves.initial_read (h : B.Solves Y) (k : ℕ) (w : List A) (q : Q) :
    readWord w (coeff k (Y (false,q,none))) = B.exactRun k w B.finish q 0 := by
  simpa only [rebuild,connect,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] using h.rebuild_read k w q 0

namespace Projection
variable (P : Projection B Y)

theorem start_value (eq : B.Solves Y) (good : B.FiniteSuccess) (w : List A) :
    (∑ q, B.init q • readWord w (P.series (false,q,none))) = B.silentValue w := by
  have stable (q : Q) : ∃ m : ℕ, ∀ t ≥ m, B.init q • readWord w (P.series (false,q,none)) =
      ∑ n ∈ range (t+1), B.init q • B.exactRun n w B.finish q 0 := by
    by_cases h : B.init q = 0
    · exact ⟨0,fun _ _ => by simp [h]⟩
    obtain ⟨m,hm⟩ := P.collect _ (initial_limited good h) w.length
    refine ⟨m,fun t ht => ?_⟩
    have e : readWord w (P.series (false,q,none)) =
        readWord w (partialSum (Y (false,q,none)) (t+1)) := by
      simp only [readWord,LinearMap.coe_mk,AddHom.coe_mk,hm _ (show m ≤ t+1 by omega)]
    rw [e,partialSum,map_sum,smul_sum]
    simp only [eq.initial_read]
  choose m hm using stable
  let t := max (univ.sup m) (fuel (Fintype.card Q) w.length)
  have full := B.bounded_correct good w le_rfl le_rfl (show fuel (Fintype.card Q) w.length ≤ t from le_max_right ..)
  rw [← full,← partial_total]
  simp only [post_coeff,start_sum]
  rw [sum_comm (s := range (t+1))]
  exact sum_congr rfl fun q _ => hm _ _ ((le_sup (mem_univ q)).trans (le_max_left ..))

theorem agree (eq : B.Solves Y) (good : B.FiniteSuccess) (w : List A) (ne : w ≠ []) :
    wordValue P.tuple B.select w = B.silentValue w := by
  change readWord w (Gap.output P.tuple B.select) = _
  have sel : Gap.output P.tuple B.select = ∑ q, B.init q • P.tuple (varH false q none) := by
    simp [Gap.output,Vars,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_option,select,varH]
  rw [sel,map_sum,← P.start_value eq good]
  apply sum_congr rfl
  intro q _
  rw [map_smul,P.body_eq (false,q,none),map_add,read_scalar,ite_eq_right ne,zero_add]
  rfl

end Projection

theorem silent_presentation (B : Machine (Option A) Q E F) (good : B.FiniteSuccess) :
    ∃ b β Z, Proper b β Z ∧ ∀ w : List A, w ≠ [] → wordValue Z B.select w = B.silentValue w := by
  obtain ⟨Y,eq⟩ := B.descent_exists
  obtain ⟨P⟩ := eq.projection
  obtain ⟨b,β,h⟩ := P.normalized eq
  exact ⟨b,β,P.tuple,h,P.agree eq good⟩

end
end Woca.Machine
