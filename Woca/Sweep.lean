module
public import Woca.Universal

@[expose] public section
namespace Woca.Counter
open Relation
abbrev Letter := Bool × Op
abbrev Pair := Bool → ℕ

def duo (a : Letter) (s t : Pair) :=
  acts a.2 (s a.1) (t a.1) ∧ t (!a.1) = s (!a.1)

def pack (b : Bool) (x y : ℕ) : Pair := fun i => if i = b then x else y

@[simp] theorem primary (b : Bool) (x y) : pack b x y b = x := by simp [pack]
@[simp] theorem other (b : Bool) (x y) : pack b x y (!b) = y := by simp [pack]

@[simp] theorem other_neg (b : Bool) (x y) : pack (!b) x y b = y := by cases b <;> rfl

theorem pair_ext (b : Bool) (s t : Pair) : s = t ↔ s b = t b ∧ s (!b) = t (!b) := by
  constructor
  · rintro rfl; simp
  rintro ⟨a,c⟩
  funext i
  cases b <;> cases i <;> simp_all

def bulk (a : Letter) : ℕ → Prog Letter
  | 0 => .skip
  | n+1 => .atom a ;;ₚ bulk a n

theorem many_dec (b : Bool) (n x y : ℕ) (t : Pair) :
    Exec duo (bulk (b,.dec) n) (pack b x y) t ↔ ∃ z, x = z+n ∧ t = pack b z y := by
  induction n generalizing x with
  | zero => simp [bulk,Exec]
  | succ n ih =>
    rw [bulk,Exec]
    have first (u) : Exec duo (.atom (b,.dec)) (pack b x y) u ↔
        x = u b+1 ∧ u = pack b (u b) y := by
      simp [Exec,duo,acts,pair_ext b u (pack b (u b) y)]
    constructor
    · rintro ⟨u,g,h⟩
      obtain ⟨e,t'⟩ := (first _).mp g
      rw [t'] at h
      obtain ⟨z,p,rfl⟩ := (ih _).mp h
      exact ⟨z,by omega,rfl⟩
    rintro ⟨z,e,rfl⟩
    exact ⟨pack b (z+n) y,(first _).mpr (by simp; omega),(ih _).mpr ⟨z,rfl,rfl⟩⟩

theorem many_inc (b : Bool) (n x y : ℕ) :
    Done duo (bulk (b,.inc) n) (pack b x y) (pack b (x+n) y) := by
  induction n generalizing x with
  | zero => exact Done.refl _
  | succ n ih =>
    have first : Done duo (.atom (b,.inc)) (pack b x y) (pack b (x+1) y) := by
      intro t
      simp [Exec,duo,acts,pair_ext b t (pack b (x+1) y)]
    rw [bulk,show x+(n+1) = x+1+n by omega]
    exact first.seq (ih _)

theorem many_other (b : Bool) (n x y : ℕ) :
    Done duo (bulk (!b,.inc) n) (pack b x y) (pack b x (y+n)) := by
  have swap (x y) : pack (!b) x y = pack b y x := by simp [pair_ext b]
  simpa only [swap] using many_inc (!b) n y x

def blockMove (b : Bool) (p q : ℕ) := bulk (b,.dec) p ;;ₚ bulk (!b,.inc) q

theorem block_spec (b : Bool) (p q x y : ℕ) (t : Pair) :
    Exec duo (blockMove b p q) (pack b x y) t ↔
      ∃ z, x = z+p ∧ t = pack b z (y+q) := by
  rw [blockMove,Exec]
  constructor
  · rintro ⟨u,g,h⟩
    obtain ⟨z,k,rfl⟩ := (many_dec ..).mp g
    exact ⟨z,k,(many_other ..).mp h⟩
  rintro ⟨z,e,rfl⟩
  exact ⟨_,(many_dec ..).mpr ⟨z,e,rfl⟩,(many_other ..).mpr rfl⟩

theorem blocks (b : Bool) (p q x y : ℕ) (t : Pair) :
    Exec duo (.star (blockMove b p q)) (pack b x y) t ↔
      ∃ k z, x = z+k*p ∧ t = pack b z (y+k*q) := by
  rw [Exec]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,x,by simp,by simp⟩
    | tail _ e ih =>
      obtain ⟨k,z,m,rfl⟩ := ih
      obtain ⟨u,n,rfl⟩ := (block_spec ..).mp e
      exact ⟨k+1,u,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul,Nat.add_assoc]⟩
  rintro ⟨k,z,rfl,rfl⟩
  induction k generalizing z with
  | zero => simp only [Nat.zero_mul,add_zero]; exact .refl
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,show z + (k*p+p) = z+p+k*p by omega,← Nat.add_assoc y]
    exact (ih (z+p)).tail ((block_spec ..).mpr ⟨z,rfl,rfl⟩)

def sweep (b : Bool) (p q r : ℕ) :=
  Prog.star (blockMove b p q) ;;ₚ bulk (b,.dec) r ;;ₚ .atom (b,.zero)

theorem sweep_spec (b : Bool) (p q r x : ℕ) (t : Pair) :
    Exec duo (sweep b p q r) (pack b x 0) t ↔ ∃ k, x = r+k*p ∧ t = pack (!b) (k*q) 0 := by
  rw [sweep,Exec]
  constructor
  · rintro ⟨u,g,h⟩
    obtain ⟨k,z,m,rfl⟩ := (blocks ..).mp g
    rw [Exec] at h
    obtain ⟨v,a,c⟩ := h
    obtain ⟨l,n,rfl⟩ := (many_dec ..).mp a
    simp [Exec,duo,acts] at c
    exact ⟨k,by omega,by simp [pair_ext b,c]⟩
  rintro ⟨k,m,rfl⟩
  refine ⟨_,(blocks ..).mpr ⟨k,r,m,rfl⟩,?_⟩
  rw [Exec]
  exact ⟨_,(many_dec ..).mpr ⟨0,by simp,rfl⟩,by simp [Exec,duo,acts]⟩

end Woca.Counter
