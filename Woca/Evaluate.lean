module
public import Woca.Length

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E F : Type*} [Field F]

noncomputable section
open scoped Classical
variable (E) [Fintype E]

def listsThrough : ℕ → Finset (List E)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun e => (listsThrough n).image (List.cons e))

variable {E}
theorem mem_listsThrough (es : List E) (t : ℕ) :
    es ∈ listsThrough E t ↔ es.length ≤ t := by
  induction t generalizing es with
  | zero => simp [listsThrough]
  | succ t ih => cases es <;> simp [listsThrough,ih]

theorem listsThrough_sum (f : List E → F) (t : ℕ) :
    ∑ es ∈ listsThrough E (t+1), f es =
      f [] + ∑ e, ∑ es ∈ listsThrough E t, f (e::es) := by
  rw [listsThrough,sum_insert (by simp),sum_biUnion]
  · congr 1
    exact sum_congr rfl fun _ _ => sum_image List.cons_injective.injOn
  intro i _ j _ ne
  apply disjoint_left.mpr
  simp only [mem_image]
  rintro _ ⟨u,_,rfl⟩ ⟨v,_,h⟩
  exact ne (List.cons.inj h).1.symm

end

variable (B : Machine (Option A) Q E F)
variable [DecidableEq A] [DecidableEq Q] [Fintype E]

def fires (q : Q) (n : ℕ) (e : E) : Prop :=
  B.src e = q ∧ B.test e = decide (0<n) ∧ (B.move e = .down → 0<n)

instance firesDec (q : Q) (n : ℕ) (e : E) : Decidable (B.fires q n e) := by
  unfold fires
  infer_instance

def consume (w : List A) (e : E) := w.take (B.letter e).toList.length = (B.letter e).toList

instance consumeDec (w : List A) (e : E) : Decidable (B.consume w e) := by
  unfold consume
  infer_instance

def stopValue (w : List A) (q : Q) (n : ℕ) :=
  if w = [] then B.final q (decide (0<n)) else 0

def bounded : ℕ → List A → Q → ℕ → F
  | 0, w, q, n => B.stopValue w q n
  | t+1, w, q, n => B.stopValue w q n + ∑ e,
      if B.fires q n e ∧ B.consume w e then
        B.weight e * bounded t (w.drop (B.letter e).toList.length) (B.dst e) ((B.move e).next n)
      else 0

omit [Field F] [Fintype E] [DecidableEq Q] [DecidableEq A] in
theorem consume_iff (es : List E) (e : E) (w : List A) :
    B.spells (e::es) = w ↔ B.consume w e ∧
      B.spells es = w.drop (B.letter e).toList.length := by
  rw [spells_cons]
  constructor
  · rintro rfl
    simp [consume]
  rintro ⟨h,k⟩
  rw [k]
  exact (congrArg (· ++ w.drop (B.letter e).toList.length) h.symm).trans (List.take_append_drop ..)

omit [Fintype E] [DecidableEq Q] [DecidableEq A] in
theorem legal_iff (q : Q) (n : ℕ) (e : E) :
    B.legal (decide (0<n)) q e ↔ B.fires q n e ∧ B.weight e ≠ 0 := by
  simp only [legal,fires,decide_eq_true_eq,and_assoc]

theorem bounded_sum (t : ℕ) (w : List A) (q : Q) (n : ℕ) :
    B.bounded t w q n =
      ∑ es ∈ listsThrough E t, if B.spells es = w then B.walk es q n else 0 := by
  induction t generalizing w q n with
  | zero => simp [bounded,stopValue,listsThrough,spells,walk,eq_comm]; split <;> simp_all
  | succ t ih =>
    rw [bounded,listsThrough_sum]
    congr 1
    · simp [stopValue,walk,spells,eq_comm]
    apply sum_congr rfl
    intro e _
    rw [ih,Finset.mul_sum,ite_sum_zero]
    apply sum_congr rfl
    intro es _
    rw [walk]
    have e₁ := B.consume_iff es e w
    have e₂ := B.legal_iff q n e
    split_ifs <;> grind

variable [Fintype Q]

def boundedValue (t : ℕ) (w : List A) := ∑ q, B.init q * B.bounded t w q 0

def fuel (m N : ℕ) := 4*grammarSize m*2^grammarSize m*(N+1)

theorem bounded_correct (h : B.FiniteSuccess) (w : List A) {N m t : ℕ}
    (len : w.length ≤ N) (size : Fintype.card Q ≤ m) (time : fuel m N ≤ t) :
    B.boundedValue t w = B.silentValue w := by
  classical
  let S := univ (α := Q) ×ˢ listsThrough E t
  have sub : (h w).toFinset ⊆ S := by
    intro p hp
    have hp' := (h w).mem_toFinset.mp hp
    exact mem_product.mpr ⟨mem_univ _,(mem_listsThrough ..).mpr
      ((success_length h hp' len size).trans time)⟩
  let f := fun p : Q × List E => if B.spells p.2 = w then B.mass p else 0
  calc
    _ = ∑ p ∈ S, f p := by
      simp only [boundedValue,bounded_sum,S,sum_product,f,mass,mul_sum,mul_ite,mul_zero]
    _ = ∑ p ∈ (h w).toFinset, f p := by
      symm
      apply sum_subset sub
      intro p _ hp
      simp only [Set.Finite.mem_toFinset,successes,Set.mem_ofPred_eq,not_and,ne_eq,not_not] at hp
      exact ite_eq_right_iff.mpr hp
    _ = _ := by
      rw [silentValue,finsum_mem_eq_finite_toFinset_sum _ (h w)]
      exact sum_congr rfl fun p hp => ite_eq_left ((h w).mem_toFinset.mp hp).1

def evalSilent (w : List A) := B.boundedValue (fuel (Fintype.card Q) w.length) w

theorem evalSilent_correct (h : B.FiniteSuccess) (w : List A) :
    B.evalSilent w = B.silentValue w :=
  B.bounded_correct h w le_rfl le_rfl le_rfl

end Woca.Machine
