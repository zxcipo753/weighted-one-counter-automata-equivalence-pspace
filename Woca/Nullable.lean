module
public import Woca.Support

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F I : Type*} [Field F]

def Plain (g : WS A F) := ∃ c : F, constantCoeff g = c • (1 : Words A F)

namespace Plain
variable {g h : WS A F}
theorem scalar (c : F) : Plain (c • (1 : WS A F)) := ⟨c,by simp⟩
theorem zero : Plain (0 : WS A F) := ⟨0,by simp⟩
theorem one : Plain (1 : WS A F) := ⟨1,by simp⟩
theorem add (u : Plain g) (v : Plain h) : Plain (g+h) := by
  obtain ⟨c,e⟩ := u
  obtain ⟨d,f⟩ := v
  exact ⟨c+d,by simp [e,f,add_smul]⟩
theorem mul (u : Plain g) (v : Plain h) : Plain (g*h) := by
  obtain ⟨c,e⟩ := u
  obtain ⟨d,f⟩ := v
  exact ⟨c*d,by simp [e,f,smul_smul,mul_comm]⟩
theorem total (s : Finset I) (f : I → WS A F) (h : ∀ i ∈ s, Plain (f i)) :
    Plain (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ g => h _ (mem_insert_of_mem g))
theorem unit (n : ℕ) : Plain (coeff n (1 : Steps A F)) := by
  rw [coeff_one]; split
  · exact one
  exact zero
theorem prod {X Y : Steps A F} {n : ℕ} (u : ∀ k ≤ n, Plain (coeff k X))
    (v : ∀ k ≤ n, Plain (coeff k Y)) : Plain (coeff n (X*Y)) := by
  rw [coeff_mul]
  apply total
  rintro ⟨i,j⟩ h
  have e : i+j = n := mem_antidiagonal.mp h
  exact (u i (by omega)).mul (v j (by omega))
end Plain

variable [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F}

omit [Fintype Q] [Fintype E] in
theorem token_plain (e : E) : Plain (B.token e) := by
  unfold token
  cases B.letter e with
  | none => exact Plain.scalar _
  | some => exact ⟨0,by simp [terminal]⟩

theorem Solves.plain (eq : B.Solves Y) (n : ℕ) (x : Head Q) : Plain (coeff n (Y x)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [eq,stepMap,map_add,map_sum]
    apply Plain.add
    · rw [coeff_C]
      split
      · exact Plain.scalar _
      exact Plain.zero
    apply Plain.total
    intro e _
    rw [factor,mul_assoc]
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul]
      exact Plain.zero
    | succ n =>
      rw [coeff_succ_X_mul,coeff_C_mul]
      apply (token_plain _).mul
      unfold afterEdge
      cases B.move e with
      | down =>
        dsimp only
        split
        · exact Plain.unit _
        rw [map_zero]; exact Plain.zero
      | stay => exact ih _ (by omega) _
      | up =>
        rw [map_add,map_sum]
        apply Plain.add
        · split
          · exact ih _ (by omega) _
          rw [map_zero]; exact Plain.zero
        apply Plain.total
        intro r _
        exact Plain.prod (fun k h => ih _ (by omega) _) (fun k h => ih _ (by omega) _)

def Nullable (B : Machine (Option A) Q E F) (x : Head Q) :=
  ∃ es, B.Segment x es ∧ B.spells es = []

structure Projection (B : Machine (Option A) Q E F) (Y : Head Q → Steps A F) where
  series : Head Q → WS A F
  empty : Head Q → F
  collect : ∀ x, B.Limited x → Collect (Y x) (series x)
  scalar : ∀ x, constantCoeff (series x) = empty x • (1 : Words A F)
  witness : ∀ x, empty x ≠ 0 → B.Nullable x
  trimmed : ∀ x, (¬ B.Limited x ∨ ¬ B.Productive x) → series x = 0 ∧ empty x = 0

theorem Solves.projection (eq : B.Solves Y) : Nonempty (Projection B Y) := by
  have sel (x : Head Q) : ∃ g : WS A F, ∃ c : F, (B.Limited x → Collect (Y x) g) ∧
      constantCoeff g = c • (1 : Words A F) ∧ (c ≠ 0 → B.Nullable x) ∧
      ((¬ B.Limited x ∨ ¬ B.Productive x) → g = 0 ∧ c = 0) := by
    by_cases bad : ¬ B.Limited x ∨ ¬ B.Productive x
    · refine ⟨0,0,fun h => ?_,by simp,by simp,fun _ => ⟨rfl,rfl⟩⟩
      rw [eq.destroy (bad.resolve_left (not_not.mpr h))]
      exact Collect.zero
    obtain ⟨g,h⟩ := eq.project (x := x) (by tauto)
    obtain ⟨k,hk⟩ := h 0
    have e := hk k le_rfl
    rw [coeff_zero_eq_constantCoeff] at e
    have plain : Plain (partialSum (Y x) k) := Plain.total _ _ fun i _ => eq.plain i x
    by_cases emp : B.Nullable x
    · obtain ⟨c,hc⟩ := plain
      exact ⟨g,c,fun _ => h,e.symm.trans hc,fun _ => emp,fun f => (bad f).elim⟩
    refine ⟨g,0,fun _ => h,?_,by simp,fun f => (bad f).elim⟩
    rw [← e,zero_smul,partialSum,map_sum]
    apply sum_eq_zero
    intro i _
    rw [← coeff_zero_eq_constantCoeff]
    by_contra nz
    obtain ⟨es,d,_,l⟩ := eq.support (x := x) (n := i) (l := 0) nz
    exact emp ⟨es,d,List.length_eq_zero_iff.mp l⟩
  choose g c h hc u z using sel
  exact ⟨⟨g,c,h,hc,u,z⟩⟩

end
end Woca.Machine
