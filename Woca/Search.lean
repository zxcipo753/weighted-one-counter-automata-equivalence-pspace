module
public import Woca.Weights

@[expose] public section
namespace Woca.Space
open Machine Succinct Process

structure Tables (A Q E : Type) where
  letters : Order A
  states : Order Q
  edges : Order E

namespace Tables
variable {A Q E S D : Type}

def merge (t : Tables A Q E) (u : Tables A S D) : Tables A (Q ⊕ S) (E ⊕ D) :=
  ⟨t.letters,t.states.sum u.states,t.edges.sum u.edges⟩

end Tables

def horizon (p : ℕ) := fuel p (cutoff p p)
def last (s r : ℕ) := 2*(scaleBits s*(r+2))
abbrev Candidate (A : Type) (p : ℕ) := Code A (slots p) (cutoff p p)

variable {A Q E : Type} [DecidableEq A] [DecidableEq Q] [Fintype Q] [Fintype E]
    (B : Machine (Option A) Q E ℚ) (T : Tables A Q E)

/-- No row, graph or matrix is stored. Each slot is examined separately. -/
def leaf (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) (i j : Vertex Q n r) :
    Process (ZMod m) :=
  total (T.states.choices T.edges) fun s =>
    give (if B.arc readAt i s = some j then (B.scaled s : ZMod m) else 0)

theorem leaf_run (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) (i j : Vertex Q n r) :
    (leaf B T n r readAt m i j).Returns (B.graph n r readAt i j : ZMod m) := by
  simp only [graph,Matrix.of_apply,Int.cast_sum]
  apply total_run
  intro s
  split
  · exact give_run _
  rw [Int.cast_zero]; exact give_run _

def oneTest (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) : Process Bool :=
  (power (T.states.vertices n r) (leaf B T n r readAt m)
    (digits (r+2)) (r+2) none (some none)).map fun x => decide (x = 0)

theorem oneTest_run (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) :
    (oneTest B T n r readAt m).Returns (decide (B.testEntry n r readAt m = 0)) :=
  map_run (power_run _ _ _ (leaf_run B T n r readAt m) _ _ _ _) _

variable [Fintype A]

def testCode {p : ℕ} (x : Candidate A p) : Process Bool :=
  let rs := unpack x
  if size rs ≤ cutoff p p then
    every (Order.fin (last (input B) (horizon p) - 1)) fun j =>
      oneTest B T (size rs) (horizon p) (read rs) (j.val+2)
  else give true

def passes {p : ℕ} (x : Candidate A p) :=
  size (unpack x) ≤ cutoff p p → B.silentValue (expand (unpack x)) = 0

theorem interval (m : ℕ) (P : ℕ → Prop) :
    (∀ j : Fin (m-1), P (j.val+2)) ↔ ∀ d, 2 ≤ d → d ≤ m → P d := by
  constructor
  · intro h d l u
    have g := h ⟨d-2,by omega⟩
    simpa only [Nat.sub_add_cancel l] using g
  intro h j
  exact h _ (by omega) (by omega)

theorem testCode_run (good : B.FiniteSuccess) {p : ℕ} (hp : Fintype.card Q ≤ p)
    (x : Candidate A p) : ∃ b, (testCode B T x).Returns b ∧ (b = true ↔ passes B x) := by
  unfold testCode passes
  dsimp only
  split
  · rename_i len
    let rs := unpack x
    let r := horizon p
    let m := last (input B) r
    let P (j : Fin (m-1)) := B.testEntry (size rs) r (read rs) (j.val+2) = 0
    obtain ⟨b,h,k⟩ := every_run (e := Order.fin (m-1))
      (body := fun j => oneTest B T (size rs) r (read rs) (j.val+2)) (P := P)
      (fun j => ⟨_,oneTest_run ..,decide_eq_true_iff⟩)
    refine ⟨b,h,k.trans ?_⟩
    have l : (expand rs).length ≤ cutoff p p := (exact_size rs).trans_le len
    have eq := B.modular_correct (expand rs) good hp l (R := r) le_rfl
      (by unfold scaleBits; omega : 0 < scaleBits (input B)) (strict_row B)
    rw [exact_size,show (fun i => (expand rs)[i]?) = read rs from funext fun i => (exact_read rs i).symm] at eq
    rw [imp_iff_right len,eq]
    exact interval m (fun d => B.testEntry (size rs) r (read rs) d = 0)
  rename_i lt
  exact ⟨true,give_run _,by simp [lt]⟩

def search (p : ℕ) : Process Bool :=
  every (T.letters.codes (slots p) (cutoff p p)) (testCode B T (p := p))

theorem search_run (good : B.FiniteSuccess) {p : ℕ} (hp : Fintype.card Q ≤ p) :
    ∃ b, (search B T p).Returns b ∧ (b = true ↔ ∀ x : Candidate A p, passes B x) :=
  every_run (testCode_run B T good hp)

end Woca.Space
