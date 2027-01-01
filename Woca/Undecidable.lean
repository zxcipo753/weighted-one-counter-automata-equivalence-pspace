module
public import Woca.Checkers

@[expose] public section
namespace Woca.Counter
open Encodable
variable {Q : Type} (d : Control Q) (n : ℕ)

theorem countdown (k : ℕ) (le : k ≤ n) (q : Q) (x : ℕ) :
    (∃ w, joint d n w q ⟨k,by omega⟩ (pack false x 0)) ↔
      ∃ u, d.check q u = true ∧ ∃ t, follows u (pack false (x+k) 0) t := by
  induction k generalizing x with
  | zero =>
    change (∃ w, joint d n w q 0 (pack false x 0)) ↔ _
    simp only [joint_trace,Nat.add_zero]
    constructor
    · rintro ⟨_,u,_,h⟩; exact ⟨u,h⟩
    rintro ⟨u,h⟩; exact ⟨_,u,rfl,h⟩
  | succ k ih =>
    have eq (w : List Input) : joint d n (none::w) q ⟨k+1,by omega⟩ (pack false x 0) ↔
        joint d n w q ⟨k,by omega⟩ (pack false (x+1) 0) := by
      unfold joint
      apply forall_congr'
      intro i
      rw [Device.run]
      cases i <;> simp [checker,nextState,pack,Move.next]
    rw [show x+(k+1) = x+1+k by omega,← ih (by omega) (x+1)]
    constructor
    · rintro ⟨w,g⟩
      cases w with
      | nil =>
        have c := g false
        simp [Device.run,checker] at c
      | cons a w =>
        cases a with
        | none => exact ⟨w,(eq _).mp g⟩
        | some a =>
          have c := g false
          rw [Device.run] at c
          simp only [checker,nextState,Nat.succ_ne_zero,false_and,ite_false] at c
          exact (Bool.false_ne_true ((sink d n false w _).symm.trans c)).elim
    rintro ⟨w,h⟩
    exact ⟨none::w,(eq _).mpr h⟩

theorem histories {p : Prog Letter} (hd : ∀ w, d.check d.start w = true ↔ traces p w) :
    (∃ w, (checker d n true).accepts w ∧ (checker d n false).accepts w) ↔
      ∃ t, Exec duo p (pack false n 0) t := by
  have e (w) : (checker d n true).accepts w ∧ (checker d n false).accepts w ↔
      joint d n w d.start ⟨n,by omega⟩ (pack false 0 0) := by
    rw [joint,Bool.forall_bool]
    exact and_comm
  simp only [e]
  rw [countdown d n n le_rfl d.start 0]
  simp only [zero_add,hd,execution]
  grind

theorem pow_input : Primrec (fun c : Nat.Partrec.Code => 2^encode c : Nat.Partrec.Code → ℕ) := by
  have step : Primrec₂ (fun _ : Nat.Partrec.Code => fun x : ℕ => 2*x) :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  refine (Primrec.nat_iterate Primrec.encode (Primrec.const 1) step).of_eq ?_
  intro c
  induction encode c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ']

theorem pullback {X Y : Type} [Primcodable X] [Primcodable Y] {P : Y → Prop} {f : X → Y}
    (h : ComputablePred P) (g : Primrec f) : ComputablePred fun x => P (f x) := by
  obtain ⟨a,k,e⟩ := ComputablePred.computable_iff.mp h
  exact ComputablePred.computable_iff.mpr ⟨_,k.comp g.to_comp,by rw [e]⟩

def Bounded {A S E : Type} (B : Acceptor A S E) (c : ℕ) :=
  ∀ w, Finite (B.Paths w) ∧ Nat.card (B.Paths w) ≤ c

def historyUnion [DecidableEq Q] := both (checker d n)

theorem promised [Fintype Q] [DecidableEq Q] {c : ℕ} (hc : 2 ≤ c) :
    Bounded (historyUnion d n) c ∧ Bounded (universal Input) c := by
  constructor
  · intro w
    let := (historyUnion d n).pathsType w
    refine ⟨inferInstance,?_⟩
    rw [historyUnion,two_count]
    split_ifs <;> omega
  intro w
  let := (universal Input).pathsType w
  exact ⟨inferInstance,by rw [universal_count]; omega⟩

/-- One fixed finite control suffices. The varying input n only supplies
the length of a forced chain of real-time initialization steps. -/
theorem ambiguity_two (c : ℕ) (hc : 2 ≤ c) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (d : Control Q),
      (∀ n, Bounded (historyUnion d n) c ∧ Bounded (universal Input) c) ∧
      ¬ ComputablePred (fun n => (historyUnion d n).language = (universal Input).language) := by
  classical
  obtain ⟨p,hp⟩ := universal_pair
  obtain ⟨Q,f,d,hd⟩ := controller p
  refine ⟨Q,f,inferInstance,d,fun k => promised d k hc,?_⟩
  intro alg
  apply ComputablePred.halting_problem 0
  apply (pullback alg.not pow_input).of_eq
  intro a
  rw [historyUnion,two_correct,histories d _ hd,not_not,hp]

end Woca.Counter
