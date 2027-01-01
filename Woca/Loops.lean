module
public import Woca.Process

@[expose] public section
namespace Woca.Space.Process
open Finset
variable {X Y : Type}

def every (e : Order X) (body : X → Process Bool) : Process Bool :=
  scan e body true (· && ·)

theorem every_run {e : Order X} {body : X → Process Bool} {P : X → Prop}
    (h : ∀ x, ∃ b, (body x).Returns b ∧ (b = true ↔ P x)) :
    ∃ b, (every e body).Returns b ∧ (b = true ↔ ∀ x, P x) := by
  let inv (n : ℕ) (b : Bool) := b = true ↔ ∀ j : Fin e.count, j.val < n → P (e.atIndex j)
  have init : inv 0 true := by simp [inv]
  have step (i : Fin e.count) (b : Bool) (g : inv i.val b) :
      ∃ y, (body (e.atIndex i)).Returns y ∧ inv (i.val+1) (b && y) := by
    obtain ⟨y,r,t⟩ := h (e.atIndex i)
    refine ⟨y,r,?_⟩
    unfold inv at g ⊢
    rw [Bool.and_eq_true,g,t]
    constructor
    · rintro ⟨a,k⟩ j lt
      by_cases eq : j = i
      · rwa [eq]
      exact a j (by omega)
    intro a
    exact ⟨fun j l => a j (by omega),a i (by omega)⟩
  obtain ⟨b,r,t⟩ := scan_run (e := e) (body := body) (op := (· && ·)) inv init step
  refine ⟨b,r,t.trans ?_⟩
  constructor
  · intro v x
    obtain ⟨j,rfl⟩ := e.atIndex.surjective x
    exact v j j.isLt
  exact fun v _ _ => v _

variable [AddCommMonoid Y]

def total (e : Order X) (body : X → Process Y) : Process Y :=
  scan e body 0 (· + ·)

theorem total_run [Fintype X] {e : Order X} {body : X → Process Y} {v : X → Y}
    (h : ∀ x, (body x).Returns (v x)) : (total e body).Returns (∑ x, v x) := by
  let term (j : ℕ) := if hj : j < e.count then v (e.atIndex ⟨j,hj⟩) else 0
  let inv (j : ℕ) (a : Y) := a = ∑ k ∈ range j, term k
  have init : inv 0 0 := by simp [inv]
  have step (i : Fin e.count) (a : Y) (g : inv i.val a) :
      ∃ y, (body (e.atIndex i)).Returns y ∧ inv (i.val+1) (a+y) := by
    refine ⟨_,h _,?_⟩
    unfold inv
    rw [sum_range_succ,← g]
    simp [term]
  obtain ⟨b,r,t⟩ := scan_run (e := e) (body := body) (op := (· + ·)) inv init step
  have eq : b = ∑ x, v x := by
    rw [t,← Fintype.sum_equiv e.atIndex (fun i => v (e.atIndex i)) v (fun _ => rfl),
      Finset.sum_fin_eq_sum_range]
  exact eq ▸ r

end Woca.Space.Process
