module
public import Woca.Decide

@[expose] public section
namespace Woca
open Finset

/-- Parallel edges are indexed by E. Start and end sets are Boolean-valued. -/
structure Acceptor (A Q E : Type*) where
  src : E → Q
  dst : E → Q
  test : E → Bool
  move : E → Move
  letter : E → A
  initial : Q → Bool
  accepts : Q → Bool → Bool

namespace Acceptor
variable {A Q E R D : Type} (B : Acceptor A Q E) (C : Acceptor A R D)

def unitWeight : Machine A Q E ℚ where
  src := B.src
  dst := B.dst
  test := B.test
  move := B.move
  letter := B.letter
  weight _ := 1
  init q := if B.initial q then 1 else 0
  final q s := if B.accepts q s then 1 else 0

/-- One constructor per edge occurrence, including coincident parallel edges. -/
def Trips : List A → Q → ℕ → Type _
  | [], q, h => { _x : Unit // B.accepts q (decide (0<h)) = true }
  | a::w, q, h => Σ e : {e : E // B.unitWeight.enabled a q h e},
      Trips w (B.dst e.val) ((B.move e.val).next h)

def Paths (w : List A) := Σ q : {q : Q // B.initial q = true}, B.Trips w q.val 0

def language (w : List A) := Nonempty (B.Paths w)

def Unambiguous := ∀ w, Subsingleton (B.Paths w)

noncomputable section
open scoped Classical
variable [Fintype E]

@[instance_reducible] def tripsType (w : List A) (q : Q) (h : ℕ) : Fintype (B.Trips w q h) := by
  induction w generalizing q h with
  | nil => rw [Trips]; infer_instance
  | cons a w ih => rw [Trips]; exact @Sigma.instFintype _ _ (fun e => ih _ _) inferInstance

theorem trip_count (w : List A) (q : Q) (h : ℕ) :
    B.unitWeight.run w B.unitWeight.finish q h = (Nat.card (B.Trips w q h) : ℚ) := by
  induction w generalizing q h with
  | nil =>
    rw [Trips,Nat.card_eq_fintype_card,Fintype.card_subtype]
    by_cases he : B.accepts q (decide (0<h)) = true <;>
      simp [Machine.run,Machine.finish,unitWeight,he]
  | cons a w ih =>
    let : ∀ q h, Fintype (B.Trips w q h) := B.tripsType w
    rw [Machine.run_cons,Trips,Nat.card_sigma,Nat.cast_sum]
    rw [sum_subtype _ (fun e => by simp : ∀ e, e ∈ univ.filter (B.unitWeight.enabled a q h) ↔
      B.unitWeight.enabled a q h e)]
    apply sum_congr rfl
    intro e _
    rw [ih,show B.unitWeight.weight e.val = 1 from rfl,one_smul]
    rfl

variable [Fintype Q]

@[instance_reducible] def pathsType (w : List A) : Fintype (B.Paths w) := by
  letI : ∀ q h, Fintype (B.Trips w q h) := B.tripsType w
  unfold Paths
  infer_instance

theorem path_count (w : List A) : B.unitWeight.value w = (Nat.card (B.Paths w) : ℚ) := by
  let : ∀ q h, Fintype (B.Trips w q h) := B.tripsType w
  rw [Machine.value,Machine.start_sum,Paths,Nat.card_sigma,Nat.cast_sum]
  have s : ∀ q, q ∈ univ.filter (fun q => B.initial q = true) ↔ B.initial q = true := by simp
  rw [← sum_subtype _ s (fun q => (Nat.card (B.Trips w q 0) : ℚ)),sum_filter]
  apply sum_congr rfl
  intro q _
  rw [B.trip_count]
  simp [unitWeight]

theorem indicator (h : B.Unambiguous) (w : List A) :
    B.unitWeight.value w = if B.language w then 1 else 0 := by
  let := B.pathsType w
  have bd := Fintype.card_le_one_iff_subsingleton.mpr (h w)
  rw [path_count,Nat.card_eq_fintype_card,language,← Fintype.card_pos_iff]
  split
  · simp [show Fintype.card (B.Paths w) = 1 by omega]
  simp [show Fintype.card (B.Paths w) = 0 by omega]

variable [Fintype R] [Fintype D]

theorem unit_eq (h : B.Unambiguous) (g : C.Unambiguous) (w : List A) :
    B.unitWeight.value w = C.unitWeight.value w ↔ (B.language w ↔ C.language w) := by
  rw [B.indicator h,C.indicator g]
  by_cases hb : B.language w <;> by_cases hc : C.language w <;> simp [hb,hc]

variable [Fintype A] [LinearOrder A]

theorem witness (h : B.Unambiguous) (g : C.Unambiguous) (ne : B.language ≠ C.language) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, ¬ (B.language w ↔ C.language w) ∧ w.length ≤ cutoff p 1 ∧
      (∀ v, key v < key w → (B.language v ↔ C.language v)) ∧
      ∃ r c, Description (block p 1) w r c ∧ r ≤ budget p 1 ∧ c ≤ 3*budget p 1 := by
  intro p
  have n : B.unitWeight.value ≠ C.unitWeight.value := fun e => ne (funext fun w =>
    propext ((B.unit_eq C h g w).mp (congrFun e w)))
  obtain ⟨w,hw,bd,d⟩ := B.unitWeight.realtime_bound C.unitWeight n
  refine ⟨w,fun e => hw.1 (sub_eq_zero.mpr ((B.unit_eq C h g w).mpr e)),bd,?_,d⟩
  exact fun v hv => (B.unit_eq C h g v).mp (sub_eq_zero.mp (hw.2 v hv))

end

theorem decide_correct [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype A]
    [LinearOrder A] [DecidableEq Q] [DecidableEq R] (h : B.Unambiguous) (g : C.Unambiguous) :
    B.unitWeight.equivalent C.unitWeight = true ↔ B.language = C.language := by
  rw [Machine.equivalent_correct]
  constructor
  · intro e; exact funext fun w => propext ((B.unit_eq C h g w).mp (congrFun e w))
  intro e; exact funext fun w => (B.unit_eq C h g w).mpr (Iff.of_eq (congrFun e w))

end Acceptor
end Woca
