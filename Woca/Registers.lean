module
public import Woca.Program

@[expose] public section
namespace Woca.Counter

inductive Op
  | inc | dec | zero
  deriving DecidableEq

instance opType : Fintype Op :=
  ⟨{.inc,.dec,.zero},fun x => by cases x <;> simp⟩

def acts : Op → ℕ → ℕ → Prop
  | .inc, x, y => y = x+1
  | .dec, x, y => x = y+1
  | .zero, x, y => x = 0 ∧ y = 0

abbrev Store := ℕ → ℕ
abbrev Code := Prog (ℕ × Op)

def sets (s : Store) (i n : ℕ) := fun j => if j = i then n else s j

def reg (a : ℕ × Op) (s t : Store) :=
  ∃ b, acts a.2 (s a.1) b ∧ t = sets s a.1 b

abbrev Works := Done reg
def inc (i : ℕ) : Code := .atom (i,.inc)
def dec (i : ℕ) : Code := .atom (i,.dec)
def zero (i : ℕ) : Code := .atom (i,.zero)
def repeatAt (i : ℕ) (p : Code) : Code := .star (dec i ;;ₚ p) ;;ₚ zero i

@[simp] theorem sets_self (s : Store) (i n : ℕ) : sets s i n i = n := by simp [sets]
@[simp] theorem sets_diff (s : Store) (n : ℕ) {i j : ℕ} (h : j ≠ i) : sets s i n j = s j :=
  ite_eq_right h

theorem inc_done (i : ℕ) (s : Store) : Works (inc i) s (sets s i (s i+1)) := by
  intro u
  simp [inc,Exec,reg,acts]

theorem dec_done {i n : ℕ} {s : Store} (h : s i = n+1) : Works (dec i) s (sets s i n) := by
  intro u
  simp [dec,Exec,reg,acts,h]

theorem loop_zero {i : ℕ} {s : Store} (p : Code) (e : s i = 0) : Works (repeatAt i p) s s := by
  apply Done.stop
  · intro t
    simp [Exec,dec,reg,acts,e]
  intro t
  have h : sets s i 0 = s := by funext j; unfold sets; split <;> grind
  simp [zero,Exec,reg,acts,e,h]

theorem loop_succ {i n : ℕ} {s t u : Store} {p : Code} (e : s i = n+1)
    (step : Works p (sets s i n) t) (ih : Works (repeatAt i p) t u) :
    Works (repeatAt i p) s u := by
  apply Done.more _ ((dec_done e).seq step) ih
  intro v
  simp [zero,Exec,reg,acts,e]

def clearReg (i : ℕ) := repeatAt i .skip
def transferReg (i j : ℕ) := repeatAt i (inc j)
def splitReg (i j k : ℕ) := repeatAt i (inc j ;;ₚ inc k)

theorem clear_done (i : ℕ) (s : Store) : Works (clearReg i) s (sets s i 0) := by
  unfold clearReg
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    have h : sets s i 0 = s := by funext j; unfold sets; split <;> grind
    rw [h]; exact loop_zero _ e
  | succ n ih =>
    have h : sets (sets s i n) i 0 = sets s i 0 := by funext; unfold sets; split_ifs <;> rfl
    exact loop_succ e (Done.refl _) (h ▸ ih _ (sets_self ..))

theorem transfer_done {i j : ℕ} (ne : i ≠ j) (s : Store) :
    Works (transferReg i j) s (sets (sets s i 0) j (s j+s i)) := by
  unfold transferReg
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    convert loop_zero (inc j) e using 1
    funext a; unfold sets; split_ifs <;> grind
  | succ n ih =>
    apply loop_succ e (inc_done _ _)
    convert ih _ (show sets (sets s i n) j (sets s i n j+1) i = n by simp [ne]) using 1
    funext a
    simp only [sets]
    split_ifs <;> grind

theorem split_done {i j k : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s : Store) :
    Works (splitReg i j k) s (sets (sets (sets s i 0) j (s j+s i)) k (s k+s i)) := by
  unfold splitReg
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    convert loop_zero (inc j ;;ₚ inc k) e using 1
    funext a; unfold sets; split_ifs <;> grind
  | succ n ih =>
    let u := sets (sets s i n) j (sets s i n j+1)
    apply loop_succ e ((inc_done _ _).seq (inc_done _ _))
    convert ih _ (show sets u k (u k+1) i = n by simp [u,ij,ik]) using 1
    funext a
    simp only [u,sets]
    split_ifs <;> grind

def copyReg (i j : ℕ) :=
  clearReg j ;;ₚ clearReg (j+1) ;;ₚ splitReg i j (j+1) ;;ₚ transferReg (j+1) i

def Agrees (k : ℕ) (s t : Store) := ∀ i, i < k → t i = s i

def Computes (k : ℕ) (p : Code) (f : Store → ℕ) := ∀ s, ∃ t,
  Works p s t ∧ Agrees k s t ∧ t k = f s

theorem copy_computes {i j : ℕ} (lt : i < j) : Computes j (copyReg i j) (fun s => s i) := by
  intro s
  have op := (clear_done j s).seq ((clear_done (j+1) _).seq
    ((split_done lt.ne (by omega : i ≠ j+1) (by omega : j ≠ j+1) _).seq
      (transfer_done (by omega : j+1 ≠ i) _)))
  refine ⟨_,op,?_,?_⟩
  · intro l hl
    simp only [sets]
    split_ifs <;> grind
  simp only [sets]
  split_ifs <;> grind

end Woca.Counter
