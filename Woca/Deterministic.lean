module
public import Woca.Control
public import Woca.SilentBound

@[expose] public section
namespace Woca.Counter
open Finset
variable {A Q : Type}

structure Device (A Q : Type) where
  start : Q
  step : Q → Bool → A → Q × Move
  safe : ∀ q a, (step q false a).2 ≠ .down
  final : Q → Bool

namespace Device
def run (d : Device A Q) : List A → Q → ℕ → Bool
  | [], q, _ => d.final q
  | a::w, q, h =>
    let e := d.step q (decide (0<h)) a
    d.run w e.1 (e.2.next h)

def accepts (d : Device A Q) (w : List A) := d.run w d.start 0 = true

open scoped Classical
def acceptor (d : Device A Q) (init : Q → Bool) : Acceptor A Q (Q × Bool × A) where
  src e := e.1
  dst e := (d.step e.1 e.2.1 e.2.2).1
  test e := e.2.1
  letter e := e.2.2
  move e := (d.step e.1 e.2.1 e.2.2).2
  initial := init
  accepts q _ := d.final q

variable [Fintype Q] [Fintype A]

theorem value_run (d : Device A Q) (init : Q → Bool) (w : List A) (q : Q) (h : ℕ) :
    (d.acceptor init).unitWeight.tailValue q h w =
      if d.run w q h then 1 else 0 := by
  unfold Machine.tailValue
  induction w generalizing q h with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.run_cons]
    let x := (q,decide (0<h),a)
    have en : (d.acceptor init).unitWeight.enabled a q h x := by
      refine ⟨rfl,rfl,rfl,?_⟩
      cases h with
      | zero => exact fun e => (d.safe q a e).elim
      | succ => exact fun _ => Nat.succ_pos _
    rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,en⟩)]
    · rw [ih,show (d.acceptor init).unitWeight.weight x = 1 by rfl,one_smul]; rfl
    rintro ⟨u,b,c⟩ he ne
    obtain ⟨h₁,h₂,h₃,_⟩ := (mem_filter.mp he).2
    exact (ne (Prod.ext h₁ (Prod.ext h₃ h₂))).elim

omit [Fintype A] in
theorem card_paths {E : Type} [Fintype E] (D : Acceptor A Q E) (w : List A) :
    D.language w ↔ 0 < Nat.card (D.Paths w) := by
  let := D.pathsType w
  rw [Acceptor.language,Nat.card_eq_fintype_card,Fintype.card_pos_iff]

end Device

def unionDevice (D : Bool → Device A Q) : Device A (Bool × Q) where
  start := (false,(D false).start)
  step q s a :=
    let e := (D q.1).step q.2 s a
    ((q.1,e.1),e.2)
  safe q a := (D q.1).safe q.2 a
  final q := !((D q.1).final q.2)

theorem union_run (D : Bool → Device A Q) (w : List A) (i : Bool) (q : Q) (h : ℕ) :
    (unionDevice D).run w (i,q) h = !((D i).run w q h) := by
  induction w generalizing q h with
  | nil => rfl
  | cons a w ih => rw [Device.run,Device.run]; exact ih _ _

def both [DecidableEq Q] (D : Bool → Device A Q) :=
  (unionDevice D).acceptor (fun q => decide (q.2 = (D q.1).start))

def universal (A : Type) : Acceptor A Unit (Unit × Bool × A) :=
  Device.acceptor ⟨(),fun _ _ _ => ((),.stay),fun _ _ => by decide,fun _ => true⟩ (fun _ => true)

variable [Fintype A] [Fintype Q] [DecidableEq Q]

theorem two_count (D : Bool → Device A Q) (w : List A) :
    Nat.card ((both D).Paths w) = (if (D true).run w (D true).start 0 then 0 else 1) +
      (if (D false).run w (D false).start 0 then 0 else 1) := by
  apply Nat.cast_injective (R := ℚ)
  rw [← Acceptor.path_count,Machine.value,Machine.start_sum]
  change (∑ q, (both D).unitWeight.init q • (both D).unitWeight.tailValue q 0 w) = _
  simp only [both,Device.value_run,Fintype.sum_prod_type,Fintype.sum_bool,union_run]
  simp [Acceptor.unitWeight,Device.acceptor]
  rw [sum_eq_single_of_mem (D true).start (mem_univ _)]
  · rw [sum_eq_single_of_mem (D false).start (mem_univ _)]
    · cases (D true).run w (D true).start 0 <;>
        cases (D false).run w (D false).start 0 <;> simp
    intro i _ ne; simp [ne]
  intro i _ ne; simp [ne]

theorem universal_count (w : List A) : Nat.card ((universal A).Paths w) = 1 := by
  let d : Device A Unit := ⟨(),fun _ _ _ => ((),.stay),fun _ _ => by decide,fun _ => true⟩
  have all : d.run w () 0 = true := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  apply Nat.cast_injective (R := ℚ)
  change ((Nat.card ((d.acceptor (fun _ => true)).Paths w)) : ℚ) = _
  rw [← Acceptor.path_count,Machine.value,Machine.start_sum,Fintype.sum_unique]
  have h := d.value_run (fun _ => true) w () 0
  simp only [all,ite_true] at h
  change (1 : ℚ) • (d.acceptor (fun _ => true)).unitWeight.tailValue () 0 w = _
  rw [h,one_smul,Nat.cast_one]

theorem two_correct (D : Bool → Device A Q) :
    (both D).language = (universal A).language ↔
      ¬ ∃ w, (D true).accepts w ∧ (D false).accepts w := by
  simp only [funext_iff,eq_iff_iff,Device.card_paths,two_count,universal_count,
    Device.accepts,not_exists]
  apply forall_congr'
  intro w
  cases (D true).run w (D true).start 0 <;> cases (D false).run w (D false).start 0 <;> decide

end Woca.Counter
