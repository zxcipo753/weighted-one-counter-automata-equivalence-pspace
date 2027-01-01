module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Computability.Halting
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
section   namespace Woca.Gap   open PowerSeries Finset   noncomputable section
abbrev Words (A F : Type*) [Field F] := MonoidAlgebra F (FreeMonoid A)
end   end Gap   end Woca   end   section   namespace Woca   open List Finset
variable {A : Type*}
def copies (u : List A) : ℕ → List A
  | 0 => []
  | e+1 => u ++ copies u e
inductive Description (L : ℕ) : List A → ℕ → ℕ → Prop
  | stop (v : List A) : Description L v 0 v.length
  | more (v u : List A) (e : ℕ) {w : List A} {p c : ℕ}
      (short : 0 < u.length ∧ u.length ≤ L) (pos : 0 < e)
      (tail : Description L w p c) :
      Description L (v ++ copies u e ++ w) (u.length + p) (v.length + c)
end Woca   end   section   namespace Woca   open Finset Submodule Module   noncomputable section
variable {F A : Type*} [Field F] [LinearOrder A]
def key (v : List A) : ℕ ×ₗ List A := toLex (v.length,v)
def First (f : List A → F) (w : List A) :=
  f w ≠ 0 ∧ ∀ v, key v < key w → f v = 0
end   end Woca   end   section   namespace Woca   open Finset Module Submodule   noncomputable section
inductive Move
  | down | stay | up
  deriving DecidableEq
def Move.next : Move → ℕ → ℕ
  | .down, h => h-1
  | .stay, h => h
  | .up, h => h+1
structure Machine (A Q E F : Type*) where
  src : E → Q
  dst : E → Q
  test : E → Bool
  letter : E → A
  move : E → Move
  weight : E → F
  init : Q → F
  final : Q → Bool → F
namespace Machine
variable {A Q E F : Type*} (B : Machine A Q E F)
open scoped Classical
def enabled (a : A) (q : Q) (h : ℕ) (e : E) : Prop :=
  B.src e = q ∧ B.letter e = a ∧ B.test e = decide (0 < h) ∧
    (B.move e = .down → 0 < h)
variable [Field F] [Fintype E] {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
def atConf (q : Q) (h : ℕ) : (Q → ℕ → M) →ₗ[F] M where
  toFun f := f q h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def run : List A → (Q → ℕ → M) →ₗ[F] (Q → ℕ → M)
  | [] => LinearMap.id
  | a::w => LinearMap.pi fun q => LinearMap.pi fun h =>
      ∑ e ∈ univ.filter (B.enabled a q h), B.weight e •
        ((atConf (F := F) (M := M) (B.dst e) ((B.move e).next h)).comp (run w))
def finish (q : Q) (h : ℕ) := B.final q (decide (0 < h))
variable [Fintype Q]
def start : (Q → ℕ → M) →ₗ[F] M :=
  ∑ q, B.init q • atConf (F := F) (M := M) q 0
def value (w : List A) := B.start (B.run w B.finish)
end Machine   end   end Woca   end   section   namespace Woca   open Finset Module   noncomputable section
def block (p b : ℕ) := 4*b*p^2+2
def height (p b : ℕ) := p*(2*b*block p b+1)
def budget (p b : ℕ) := (height p b + 1)*block p b
def grammarSize (p : ℕ) := 11*(p+1)^2
def branchSize (p b : ℕ) := grammarSize p * (block p b)^2
def cutoff (p b : ℕ) := branchSize p b * 2^(branchSize p b-2) * (4*budget p b+1)^2
namespace Machine
variable {A Q E R D F : Type*} [Field F] (B : Machine A Q E F) (C : Machine A R D F)
open scoped Classical
def difference : Machine A (Q ⊕ R) (E ⊕ D) F where
  src := Sum.map B.src C.src
  dst := Sum.map B.dst C.dst
  letter := Sum.elim B.letter C.letter
  test := Sum.elim B.test C.test
  move := Sum.elim B.move C.move
  weight := Sum.elim B.weight C.weight
  init := Sum.elim B.init (-C.init)
  final := Sum.elim B.final C.final
end Machine   end   end Woca   end   section   namespace Woca.Gap   open PowerSeries Finset   noncomputable section
variable {A Q F : Type*} [Field F] [Fintype A] [Fintype Q]
abbrev WS (A F : Type*) [Field F] := PowerSeries (Words A F)
end   end Gap   end Woca   end   section   namespace Woca.Machine   open Gap PowerSeries Finset   noncomputable section   open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A] (B : Machine A Q E F)
abbrev Vars (Q : Type*) [Fintype Q] :=
  (Bool × Fin 3 × Q × Q) ⊕ (Bool × Q × Q) ⊕ (Bool × Q × Option Q) ⊕
    Fin ((Fintype.card Q)^2 + 20*Fintype.card Q + 11)
def pair (s : Bool) (q r : Q) : Vars Q := .inr (.inl (s,q,r))
def base (s : Bool) (q : Q) : Option Q → F
  | none => B.final q s
  | some _ => 0
end   end Machine   end Woca   end   section   namespace Woca.Machine   open Gap PowerSeries Finset FreeMonoid   noncomputable section   open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A] (B : Machine A Q E F) [LinearOrder A] {R D : Type*} [Fintype R] [Fintype D]
theorem realtime_bound (C : Machine A R D F) (ne : B.value ≠ C.value) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, First (B.value - C.value) w ∧ w.length ≤ cutoff p 1 ∧
      ∃ r c, Description (block p 1) w r c ∧ r ≤ budget p 1 ∧ c ≤ 3*budget p 1 := by sorry
end   end Machine   end Woca   end   section   namespace Woca.Machine   open Finset
variable {A Q E F : Type*} [Field F] (B : Machine (Option A) Q E F)
def spells (es : List E) := es.filterMap B.letter
def legal (s : Bool) (q : Q) (e : E) : Prop :=
  B.src e = q ∧ B.test e = s ∧ (B.move e = .down → s = true) ∧ B.weight e ≠ 0
open scoped Classical   noncomputable section
def walk : List E → Q → ℕ → F
  | [], q, n => B.final q (decide (0 < n))
  | e::es, q, n => if B.legal (decide (0<n)) q e then
        B.weight e * walk es (B.dst e) ((B.move e).next n) else 0
def mass (p : Q × List E) := B.init p.1 * B.walk p.2 p.1 0
def successes (w : List A) := {p : Q × List E | B.spells p.2 = w ∧ B.mass p ≠ 0}
def FiniteSuccess := ∀ w, (B.successes w).Finite
def silentValue (w : List A) := ∑ᶠ p ∈ B.successes w, B.mass p
abbrev Head (Q : Type*) := Bool × Q × Option Q
inductive Segment : Head Q → List E → Prop
  | stop {s q} (ok : B.final q s ≠ 0) : Segment (s,q,none) []
  | drop {s q e} (ok : B.legal s q e) (m : B.move e = .down) :
      Segment (s,q,some (B.dst e)) [e]
  | flat {s q e t es} (ok : B.legal s q e) (m : B.move e = .stay)
      (child : Segment (s,B.dst e,t) es) : Segment (s,q,t) (e::es)
  | rise {s q e es} (ok : B.legal s q e) (m : B.move e = .up)
      (child : Segment (true,B.dst e,none) es) : Segment (s,q,none) (e::es)
  | join {s q e r t es fs} (ok : B.legal s q e) (m : B.move e = .up)
      (first : Segment (true,B.dst e,some r) es)
      (last : Segment (s,r,t) fs) : Segment (s,q,t) (e::(es ++ fs))
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset   open scoped Classical
variable {A Q E F : Type*} [Field F] (B : Machine (Option A) Q E F)
def Limited (x : Head Q) := ∀ w : List A, ∃ k : ℕ,
    ∀ es, B.Segment x es → B.spells es = w → es.length ≤ k
def Inside (x y : Head Q) (a b : List A) := ∀ es, B.Segment y es →
    ∃ fs, B.Segment x fs ∧ B.spells fs = a ++ B.spells es ++ b ∧ es.length < fs.length
variable {B} {x y z : Head Q}
theorem Inside.trans (h : B.Inside x y [] []) (g : B.Inside y z [] []) : B.Inside x z [] [] := by
  intro es d
  obtain ⟨fs,s,u,v⟩ := g es d
  obtain ⟨gs,t,i,j⟩ := h fs s
  exact ⟨gs,t,by simp [i,u],v.trans j⟩
variable [Fintype Q]
def lowerHeads (B : Machine (Option A) Q E F) (x : Head Q) :=
  univ.filter (fun z => z = x ∨ B.Inside x z [] [])
def level (B : Machine (Option A) Q E F) (x : Head Q) := (B.lowerHeads x).card
end   end Machine   end Woca   end   section   namespace Woca   noncomputable section   open Finset PowerSeries
variable {R I : Type*} [Ring R]
abbrev Tower (R : Type*) [Ring R] := PowerSeries (PowerSeries R)
def partialSum (H : Tower R) (n : ℕ) := ∑ i ∈ range n, coeff i H
def Collect (H : Tower R) (g : PowerSeries R) := ∀ l, ∃ t : ℕ,
  ∀ n, t ≤ n → coeff l (partialSum H n) = coeff l g
namespace Collect
variable {H K : Tower R} {g h : PowerSeries R}
theorem constant (g : PowerSeries R) : Collect (C g) g := by
  intro l
  refine ⟨1,fun n hn => ?_⟩
  have m : 0 ∈ range n := mem_range.mpr hn
  simp [partialSum,coeff_C,m]
theorem zero : Collect (0 : Tower R) 0 := by simpa using constant (0 : PowerSeries R)
theorem add (u : Collect H g) (v : Collect K h) : Collect (H+K) (g+h) := by
  intro l
  obtain ⟨n,hn⟩ := u l
  obtain ⟨m,hm⟩ := v l
  refine ⟨max n m,fun t ht => ?_⟩
  simp only [partialSum,map_add,sum_add_distrib]
  exact congrArg₂ (· + ·) (hn t (by omega)) (hm t (by omega))
end Collect   end   end Woca   end   section   namespace Woca.Machine   open Finset
variable {A Q E F : Type*} [Field F]
noncomputable section   open scoped Classical
variable (E) [Fintype E] {E}
end
variable (B : Machine (Option A) Q E F) [DecidableEq A] [DecidableEq Q] [Fintype E]
def fires (q : Q) (n : ℕ) (e : E) : Prop :=
  B.src e = q ∧ B.test e = decide (0<n) ∧ (B.move e = .down → 0<n)
instance firesDec (q : Q) (n : ℕ) (e : E) : Decidable (B.fires q n e) := by
  unfold fires
  infer_instance
def fuel (m N : ℕ) := 4*grammarSize m*2^grammarSize m*(N+1)
end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries   open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] (B : Machine (Option A) Q E F)
abbrev Test (Q F : Type*) := Q → ℕ → F
def exactRun : ℕ → List A → Module.End F (Test Q F)
  | 0, [] => LinearMap.id
  | 0, _::_ => 0
  | n+1, [] => (B.run [none]).comp (exactRun n [])
  | n+1, a::x => (B.run [none]).comp (exactRun n (a::x)) +
      (B.run [some a]).comp (exactRun n x)
variable [Fintype Q]
def post (x : List A) : Test Q F →ₗ[F] PowerSeries F where
  toFun g := PowerSeries.mk fun n => B.start (B.exactRun n x g)
  map_add' g f := by ext; simp
  map_smul' c g := by ext; simp
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries
variable {A Q E F : Type*} [Field F] [Fintype E] (B : Machine (Option A) Q E F)
open scoped Classical
variable [Fintype Q]
def totalPoly (w : List A) : Polynomial F :=
  ∑ n ∈ range (fuel (Fintype.card Q) w.length + 1),
      Polynomial.monomial n (coeff n (B.post w B.finish))
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries Gap   open scoped Classical
variable {A Q E F R : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A] [Ring R]
abbrev Steps (A F : Type*) [Field F] := Tower (Words A F)
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries Gap   open scoped Classical
variable {A Q E F R I : Type*} [Field F] [Ring R]
def Hit (H : Tower R) (n l : ℕ) := coeff l (coeff n H) ≠ 0
namespace Hit
variable {n l : ℕ} {H K : Tower R}
theorem add (h : Hit (H+K) n l) : Hit H n l ∨ Hit K n l := by
  by_contra! h'
  simp [Hit] at h'
  exact h (by simp [h'])
theorem total {s : Finset I} {f : I → Tower R} (h : Hit (∑ i ∈ s, f i) n l) : ∃ i ∈ s, Hit (f i) n l := by
  by_contra! z
  apply h
  rw [map_sum,map_sum]
  exact sum_eq_zero fun i hi => not_not.mp (z i hi)
end Hit
variable [Fintype E] [Fintype Q] [Fintype A] {B : Machine (Option A) Q E F}
def Productive (B : Machine (Option A) Q E F) (x : Head Q) := ∃ es, B.Segment x es
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries Gap   open scoped Classical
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
theorem total (s : Finset I) (f : I → WS A F) (h : ∀ i ∈ s, Plain (f i)) : Plain (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ g => h _ (mem_insert_of_mem g))
theorem unit (n : ℕ) : Plain (coeff n (1 : Steps A F)) := by
  rw [coeff_one]; split
  · exact one
  exact zero
end Plain
variable [Fintype E] [Fintype Q] [Fintype A] {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F}
def Nullable (B : Machine (Option A) Q E F) (x : Head Q) :=
  ∃ es, B.Segment x es ∧ B.spells es = []
structure Projection (B : Machine (Option A) Q E F) (Y : Head Q → Steps A F) where
  series : Head Q → WS A F
  empty : Head Q → F
  collect : ∀ x, B.Limited x → Collect (Y x) (series x)
  scalar : ∀ x, constantCoeff (series x) = empty x • (1 : Words A F)
  witness : ∀ x, empty x ≠ 0 → B.Nullable x
  trimmed : ∀ x, (¬ B.Limited x ∨ ¬ B.Productive x) → series x = 0 ∧ empty x = 0
end   end Machine   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Finset PowerSeries Gap   open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A] (B : Machine (Option A) Q E F)
namespace Projection
variable {B} {Y : Head Q → Steps A F} (P : Projection B Y)
def body (x : Head Q) := P.series x - P.empty x • (1 : WS A F)
end Projection   end   end Machine   end Woca   end   section   namespace Woca   noncomputable section   open PowerSeries Matrix Finset
variable {F I Q : Type*} [Field F]
abbrev Bi (F : Type*) [Field F] := Polynomial (Polynomial F)
end   end Woca   end   section   namespace Woca.Machine   noncomputable section   open Matrix PowerSeries Finset Submodule Module   open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [DecidableEq Q] (B : Machine (Option A) Q E F)
abbrev Short (A : Type*) (L : ℕ) := {v : List A // v.length ≤ L}
variable {L m : ℕ} (T : Short A L → Matrix Q Q (Bi F))
def flatCol (m : ℕ) (v : Short A L) (i : Q × Q × Fin (m+1)) :=
  (T v i.1 i.2.1).coeff i.2.2.val
structure RelationRow (m : ℕ) where
  pre : List A
  n : ℕ
  v : Fin n → Short A L
  c : Fin n → Polynomial F
  rel : ∑ i, c i • flatCol T m (v i) = 0
namespace RelationRow
variable {T} (d : RelationRow T m)
def word (i : Fin d.n) := d.pre ++ (d.v i).val
def total (B : Machine (Option A) Q E F) (y : List A) :=
  ∑ i, d.c i * B.totalPoly (d.word i ++ y)
end RelationRow   end   end Machine   end Woca   end   section   namespace Woca   open Finset
structure Acceptor (A Q E : Type*) where
  src : E → Q
  dst : E → Q
  test : E → Bool
  move : E → Move
  letter : E → A
  initial : Q → Bool
  accepts : Q → Bool → Bool
namespace Acceptor
variable {A Q E R D : Type} (B : Acceptor A Q E)
def unitWeight : Machine A Q E ℚ where
  src := B.src
  dst := B.dst
  test := B.test
  move := B.move
  letter := B.letter
  weight _ := 1
  init q := if B.initial q then 1 else 0
  final q s := if B.accepts q s then 1 else 0
def Trips : List A → Q → ℕ → Type _
  | [], q, h => { _x : Unit // B.accepts q (decide (0<h)) = true }
  | a::w, q, h => Σ e : {e : E // B.unitWeight.enabled a q h e},
      Trips w (B.dst e.val) ((B.move e.val).next h)
def Paths (w : List A) := Σ q : {q : Q // B.initial q = true}, B.Trips w q.val 0
def language (w : List A) := Nonempty (B.Paths w)
end Acceptor   end Woca   end   section   namespace Woca   namespace Machine   open Gap
variable {A Q E F S D : Type*} [Field F] [Fintype A] [LinearOrder A] [Fintype Q] [Fintype S] [Fintype E] [Fintype D] (B : Machine (Option A) Q E F) (C : Machine (Option A) S D F)
theorem silent_bound (b : B.FiniteSuccess) (c : C.FiniteSuccess) (ne : B.silentValue ≠ C.silentValue) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, First (B.silentValue - C.silentValue) w ∧ w.length ≤ cutoff p p ∧
      ∃ u v, Description (block p p) w u v ∧ u ≤ budget p p ∧ v ≤ 3*budget p p := by sorry
variable [DecidableEq Q] [DecidableEq S] [DecidableEq F]
end Machine   namespace Acceptor   open Finset
variable {A Q E S D : Type} (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) S D)
def silentLanguage (w : List A) := (B.unitWeight.successes w).Nonempty
def UniquePaths := ∀ w, (B.unitWeight.successes w).Subsingleton
theorem unit_walk (es : List E) (q : Q) (n : ℕ) : B.unitWeight.walk es q n ≠ 0 → B.unitWeight.walk es q n = 1 := by
  induction es generalizing q n with
  | nil => simp [Machine.walk,unitWeight]
  | cons e es ih =>
    rw [Machine.walk]
    split
    · rw [show B.unitWeight.weight e = 1 from rfl,one_mul]
      exact ih _ _
    simp
theorem unit_mass (p : Q × List E) : B.unitWeight.mass p ≠ 0 → B.unitWeight.mass p = 1 := by
  intro ne
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
  rw [Machine.mass,B.unit_walk _ _ _ b,mul_one]
  simpa [unitWeight] using a
theorem count (h : B.unitWeight.FiniteSuccess) (w : List A) : B.unitWeight.silentValue w = ((h w).toFinset.card : ℚ) := by
  rw [Machine.silentValue,finsum_mem_eq_finite_toFinset_sum _ (h w)]
  calc
    _ = ∑ _ ∈ (h w).toFinset, (1 : ℚ) := sum_congr rfl fun p hp =>
      B.unit_mass p ((h w).mem_toFinset.mp hp).2
    _ = _ := by simp
variable [Fintype A] [LinearOrder A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]
theorem silent_witness (h : B.UniquePaths) (g : C.UniquePaths) (ne : B.silentLanguage ≠ C.silentLanguage) :
    let p := Fintype.card Q + Fintype.card S
    ∃ w, ¬ (B.silentLanguage w ↔ C.silentLanguage w) ∧ w.length ≤ cutoff p p ∧
      (∀ v, key v < key w → (B.silentLanguage v ↔ C.silentLanguage v)) ∧
      ∃ r c, Description (block p p) w r c ∧ r ≤ budget p p ∧ c ≤ 3*budget p p := by sorry
end Acceptor   end Woca   end   section   namespace Woca
inductive Tree (E : Type)
  | empty
  | stay (e : E) (tail : Tree E)
  | rise (e : E) (inside : Tree E) (down : E) (tail : Tree E)
def Tree.edges {E} : Tree E → List E
  | .empty => []
  | .stay e t => e::t.edges
  | .rise e u d t => e::(u.edges ++ d::t.edges)
namespace Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E)
inductive Parse : Bool → Q → Q → Tree E → Prop
  | empty {s q} : Parse s q q .empty
  | stay {s q r e t} (ok : B.unitWeight.legal s q e) (m : B.move e = .stay)
      (k : Parse s (B.dst e) r t) : Parse s q r (.stay e t)
  | rise {s q r e u d t} (ok : B.unitWeight.legal s q e) (m : B.move e = .up)
      (first : Parse true (B.dst e) (B.src d) u)
      (back : B.unitWeight.legal true (B.src d) d) (down : B.move d = .down)
      (last : Parse s (B.dst d) r t) : Parse s q r (.rise e u d t)
def ZeroEnd := ∀ q, B.accepts q true = false
variable {B} {q r : Q} (B)
def trees (w : List A) : Set (Q × Tree E) :=
  {p | B.initial p.1 = true ∧
    (∃ r, B.Parse false p.1 r p.2 ∧ B.accepts r false = true) ∧ B.unitWeight.spells p.2.edges = w}
end Acceptor   end Woca   end   section   namespace Woca.Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E)
abbrev Extended (Q E : Type) := E ⊕ Option (Q × Bool)
def drain : Acceptor (Option A) (Option Q) (Extended Q E) where
  src := Sum.elim (some ∘ B.src) (Option.map Prod.fst)
  dst := Sum.elim (some ∘ B.dst) (fun _ => none)
  test := Sum.elim B.test fun
    | none => true
    | some (q,s) => B.accepts q s && s
  move := Sum.elim B.move fun
    | none => .down
    | some (q,s) => if B.accepts q s then .stay else .down
  letter := Sum.elim B.letter fun _ => none
  initial := (Option.elim · false B.initial)
  accepts := fun q s => q.isNone && !s
end Acceptor   end Woca   end   section   namespace Woca.Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E) (w : List A)
def parses := B.drain.trees w
def generated := (B.parses w).Nonempty
def UniqueTrees := ∀ v, (B.parses v).Subsingleton
end Acceptor   end Woca   end   section   namespace Woca   open Finset   namespace Machine
variable {A Q E F : Type} (B : Machine A Q E F)
def reading : Machine (Option A) Q E F := { B with letter := some ∘ B.letter }
variable [Field F] [Fintype E] [Fintype Q]
end Machine   namespace Acceptor
variable {A Q E : Type} (B : Acceptor A Q E)
def reading : Acceptor (Option A) Q E := { B with letter := some ∘ B.letter }
end Acceptor   end Woca   end   section   namespace Woca.Machine   open Finset
variable {A Q E : Type*} (B : Machine (Option A) Q E ℚ)
abbrev Slot (Q E : Type*) := Unit ⊕ Q ⊕ (Q × Bool) ⊕ E
def original : Slot Q E → ℚ
  | .inl _ => 1
  | .inr (.inl q) => B.init q
  | .inr (.inr (.inl (q,b))) => B.final q b
  | .inr (.inr (.inr e)) => B.weight e
variable [Fintype Q] [Fintype E]
def denom := ∏ s, (B.original s).den
def scaled (s : Slot Q E) : ℤ :=
  (B.denom / (B.original s).den : ℕ) * (B.original s).num
abbrev Vertex (Q : Type*) (N R : ℕ) := Option (Option (Fin (N+1) × Q × Fin (R+1)))
def point (N R i : ℕ) (q : Q) (h : ℕ) : Vertex Q N R :=
  some (some (⟨min i N,Nat.lt_succ_of_le (Nat.min_le_right i N)⟩,q,
    ⟨min h R,Nat.lt_succ_of_le (Nat.min_le_right h R)⟩))
variable [DecidableEq A] [DecidableEq Q] {N R : ℕ}
def arc (read : ℕ → Option A) : Vertex Q N R → Slot Q E → Option (Vertex Q N R)
  | none, .inr (.inl q) => some (point N R 0 q 0)
  | some none, .inl _ => some (some none)
  | some (some (i,q,h)), .inr (.inr (.inl (r,b))) =>
    if (r,b) = (q,decide (0<h.val)) ∧ i.val = N then some (some none) else none
  | some (some (i,q,h)), .inr (.inr (.inr e)) =>
    if B.fires q h.val e ∧ (B.letter e = none ∨ B.letter e = read i.val) then
      some (point N R (i.val+(B.letter e).toList.length) (B.dst e) ((B.move e).next h.val))
    else none
  | _, _ => none
end Machine   end Woca   end   section   namespace Woca.Succinct
variable {A : Type} {K N : ℕ}
abbrev Row (A : Type) (K N : ℕ) := (Fin K → Option A) × Fin (N+2)
abbrev Code (A : Type) (K N : ℕ) := Fin K → Option (Row A K N)
def unpack (x : Fin K → Option A) := (List.ofFn x).filterMap id
def width (r : Row A K N) := (unpack r.1).length * r.2.val
def size : List (Row A K N) → ℕ
  | [] => 0
  | r::rs => width r + size rs
def read : List (Row A K N) → ℕ → Option A
  | [], _ => none
  | r::rs, i => if i < width r then
      (unpack r.1)[i % (unpack r.1).length]? else read rs (i-width r)
def slots (p : ℕ) := 4*budget p p + 1
end Succinct   end Woca   end   section   namespace Woca.Space
structure Order (X : Type) where
  count : ℕ
  atIndex : Fin count ≃ X
namespace Order
variable {X Y : Type}
def fin (n : ℕ) : Order (Fin n) := ⟨n,Equiv.refl _⟩
def bool : Order Bool := ⟨2,finTwoEquiv⟩
def unit : Order Unit := ⟨1,finOneEquiv⟩
def option (a : Order X) : Order (Option X) :=
  ⟨a.count+1,(finSuccEquiv _).trans (Equiv.optionCongr a.atIndex)⟩
def sum (a : Order X) (b : Order Y) : Order (X ⊕ Y) :=
  ⟨a.count+b.count,finSumFinEquiv.symm.trans (a.atIndex.sumCongr b.atIndex)⟩
def pair (a : Order X) (b : Order Y) : Order (X × Y) :=
  ⟨a.count*b.count,finProdFinEquiv.symm.trans (a.atIndex.prodCongr b.atIndex)⟩
def array (a : Order X) : (k : ℕ) → Order (Fin k → X) :=
  Nat.rec
    ⟨1,⟨fun _ => Fin.elim0,fun _ => 0,fun _ => Subsingleton.elim _ _,
        fun _ => funext fun i => Fin.elim0 i⟩⟩
    (fun _ rec =>
      let t := a.pair rec
      ⟨t.count,t.atIndex.trans (Fin.consEquiv (fun _ => X))⟩)
theorem card [Fintype X] (a : Order X) : a.count = Fintype.card X := by
  simpa using Fintype.card_congr a.atIndex
def codes (a : Order X) (k n : ℕ) : Order (Succinct.Code X k n) :=
  (((a.option.array k).pair (fin (n+2))).option).array k
def vertices (a : Order X) (n r : ℕ) : Order (Machine.Vertex X n r) :=
  ((fin (n+1)).pair (a.pair (fin (r+1)))).option.option
def choices (a : Order X) (b : Order Y) : Order (Machine.Slot X Y) :=
  unit.sum (a.sum ((a.pair bool).sum b))
end Order
def Fits (X : Type) (k : ℕ) := ∃ _ : Fintype X, Fintype.card X ≤ 2^k
namespace Fits
variable {X Y : Type} {a b : ℕ}
theorem mono (h : Fits X a) (g : a ≤ b) : Fits X b := by
  obtain ⟨f,k⟩ := h
  exact ⟨f,k.trans (Nat.pow_le_pow_right (by decide) g)⟩
theorem unit : Fits Unit 0 := ⟨inferInstance,by simp⟩
theorem bool : Fits Bool 1 := ⟨inferInstance,by simp⟩
theorem fin {n : ℕ} (h : n ≤ 2^a) : Fits (Fin n) a := ⟨inferInstance,by simpa⟩
theorem pair (h : Fits X a) (g : Fits Y b) : Fits (X × Y) (a+b) := by
  obtain ⟨f,k⟩ := h
  obtain ⟨l,m⟩ := g
  exact ⟨inferInstance,by rw [Fintype.card_prod,pow_add]; exact Nat.mul_le_mul k m⟩
theorem sum (h : Fits X a) (g : Fits Y a) : Fits (X ⊕ Y) (a+1) := by
  obtain ⟨f,k⟩ := h
  obtain ⟨l,m⟩ := g
  exact ⟨inferInstance,by rw [Fintype.card_sum,pow_succ]; omega⟩
theorem option (h : Fits X a) : Fits (Option X) (a+1) := by
  obtain ⟨f,k⟩ := h
  exact ⟨inferInstance,by rw [Fintype.card_option,pow_succ,Nat.mul_succ,Nat.mul_one]; exact Nat.add_le_add k (Nat.succ_le_of_lt (Nat.two_pow_pos a))⟩
theorem array (h : Fits X a) (n : ℕ) : Fits (Fin n → X) (a*n) := by
  obtain ⟨f,k⟩ := h
  exact ⟨inferInstance,by rw [Fintype.card_fun,Fintype.card_fin,pow_mul]; exact Nat.pow_le_pow_left k _⟩
theorem sigma {T : X → Type} (h : Fits X a) (g : ∀ x, Fits (T x) b) : Fits (Σ x, T x) (a+b) := by
  obtain ⟨f,k⟩ := h
  unfold Fits at g
  choose d hd using g
  let : ∀ x, Fintype (T x) := d
  refine ⟨inferInstance,?_⟩
  rw [Fintype.card_sigma,pow_add]
  calc
    _ ≤ ∑ _ : X, 2^b := Finset.sum_le_sum fun i _ => hd i
    _ = Fintype.card X * 2^b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ k
theorem count (h : Fits X a) (e : Order X) : e.count ≤ 2^a := by
  obtain ⟨f,k⟩ := h
  rw [e.card]; exact k
end Fits   end Space   end Woca   end   section   namespace Woca.Space
structure Process (X : Type) where
  State : Type
  start : State
  step : State → X ⊕ State
namespace Process
variable {X Y Z : Type}
inductive Run (p : Process X) : p.State → X → Prop
  | done {s x} (h : p.step s = .inl x) : Run p s x
  | next {s t x} (h : p.step s = .inr t) (r : Run p t x) : Run p s x
def Returns (p : Process X) := p.Run p.start
def give (x : X) : Process X := ⟨Unit,(),fun _ => .inl x⟩
def map (p : Process X) (f : X → Y) : Process Y :=
  ⟨p.State,p.start,fun s => Sum.map f id (p.step s)⟩
def bind (p : Process X) (q : X → Process Y) : Process Y where
  State := p.State ⊕ Σ x, (q x).State
  start := .inl p.start
  step
    | .inl s => match p.step s with
      | .inl x => .inr (.inr ⟨x,(q x).start⟩)
      | .inr t => .inr (.inl t)
    | .inr ⟨x,s⟩ => match (q x).step s with
      | .inl y => .inl y
      | .inr t => .inr (.inr ⟨x,t⟩)
def scan (e : Order X) (body : X → Process Y) (z : Z) (op : Z → Y → Z) : Process Z where
  State := (Fin (e.count+1) × Z) ⊕ Σ i : Fin e.count, Z × (body (e.atIndex i)).State
  start := .inl (0,z)
  step
    | .inl (j,a) =>
      if h : j.val < e.count then
        let i : Fin e.count := ⟨j.val,h⟩
        .inr (.inr ⟨i,a,(body (e.atIndex i)).start⟩)
      else .inl a
    | .inr ⟨i,a,s⟩ =>
      match (body (e.atIndex i)).step s with
      | .inl y => .inr (.inl (i.succ,op a y))
      | .inr t => .inr (.inr ⟨i,a,t⟩)
end Process   end Space   end Woca   end   section   namespace Woca.Space.Process   open Finset
variable {X Y : Type}
def every (e : Order X) (body : X → Process Bool) : Process Bool :=
  scan e body true (· && ·)
variable [AddCommMonoid Y]
def total (e : Order X) (body : X → Process Y) : Process Y :=
  scan e body 0 (· + ·)
end Process   end Space   end Woca   end   section   namespace Woca.Space.Process
variable {V : Type} [DecidableEq V] {m : ℕ}
def multiply (p q : Process (ZMod m)) :=
  p.bind fun x => q.map (x * ·)
def power (e : Order V) (entry : V → V → Process (ZMod m)) : ℕ → ℕ → V → V → Process (ZMod m)
  | 0,t,i,j => if t = 0 then give (if i=j then 1 else 0) else entry i j
  | d+1,t,i,j => total e fun v =>
      multiply (power e entry d (t/2) i v) (power e entry d (t-t/2) v j)
end Process   end Space   end Woca   end   section   namespace Woca.Space   open Machine Finset
def digits (x : ℕ) := Nat.log 2 x + 1
def precision (x : ℚ) := max (digits x.num.natAbs) (digits x.den)
def scaleBits (s : ℕ) := s*s+s+s+1
variable {A Q E : Type} (B : Machine (Option A) Q E ℚ) [Fintype Q] [Fintype E] [Fintype A]
def width := univ.sup fun i => precision (B.original i)
def input := Fintype.card A + Fintype.card Q + Fintype.card (Slot Q E) + width B + 1
theorem table_size : Fintype.card (Slot Q E) ≤ input B := (Nat.le_add_left _ (Fintype.card A + Fintype.card Q)).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))
theorem state_size : Fintype.card Q ≤ input B := ((Nat.le_add_left _ (Fintype.card A)).trans (Nat.le_add_right _ (Fintype.card (Slot Q E)))).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))
theorem letter_size : Fintype.card A ≤ input B := ((Nat.le_add_right _ (Fintype.card Q)).trans (Nat.le_add_right _ (Fintype.card (Slot Q E)))).trans ((Nat.le_add_right _ (width B)).trans (Nat.le_add_right _ 1))
end Space   end Woca   end   section   namespace Woca.Space   open Machine Succinct Process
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
variable {A Q E : Type} [DecidableEq A] [DecidableEq Q] [Fintype Q] [Fintype E] (B : Machine (Option A) Q E ℚ) (T : Tables A Q E)
def leaf (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) (i j : Vertex Q n r) : Process (ZMod m) :=
  total (T.states.choices T.edges) fun s =>
    give (if B.arc readAt i s = some j then (B.scaled s : ZMod m) else 0)
def oneTest (n r : ℕ) (readAt : ℕ → Option A) (m : ℕ) : Process Bool :=
  (power (T.states.vertices n r) (leaf B T n r readAt m)
    (digits (r+2)) (r+2) none (some none)).map fun x => decide (x = 0)
variable [Fintype A]
def testCode {p : ℕ} (x : Candidate A p) : Process Bool :=
  let rs := unpack x
  if size rs ≤ cutoff p p then
    every (Order.fin (last (input B) (horizon p) - 1)) fun j =>
      oneTest B T (size rs) (horizon p) (read rs) (j.val+2)
  else give true
def search (p : ℕ) : Process Bool :=
  every (T.letters.codes (slots p) (cutoff p p)) (testCode B T (p := p))
end Space   end Woca   end   section   namespace Woca.Space   open Machine Succinct
def wordBits (s : ℕ) := branchSize s s + branchSize s s + slots s * 2
def timeBits (s : ℕ) := 2 + grammarSize s + grammarSize s + (wordBits s + 1) + 2
def modBits (s : ℕ) := 1 + (scaleBits s + timeBits s)
def vertexBits (s : ℕ) := wordBits s + 2 + (s + timeBits s) + 2
def codeBits (s : ℕ) := ((s+1)*slots s + (wordBits s+2) + 1)*slots s
def entryBits (s : ℕ) := s + modBits s + 2 + timeBits s * (vertexBits s + 2*modBits s + 3)
def registerBits (s : ℕ) := codeBits s + 1 + (modBits s + 1 + entryBits s + 2) + 2
variable {p s : ℕ}
theorem slots_mono (h : p ≤ s) : slots p ≤ slots s := by
  unfold slots budget height block
  gcongr
theorem shape_mono (h : p ≤ s) : branchSize p p ≤ branchSize s s := by
  unfold branchSize grammarSize block
  gcongr
theorem word_width (h : p ≤ s) : cutoff p p ≤ 2^wordBits s := by
  have q := shape_mono h
  have k := slots_mono h
  change branchSize p p * 2^(branchSize p p-2) * (slots p)^2 ≤ _
  rw [wordBits,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (q.trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ 2).trans q))) (Nat.pow_le_pow_left
      (k.trans Nat.lt_two_pow_self.le) _)
theorem extent (h : p ≤ s) : cutoff p p + 2 ≤ 2^(wordBits s+2) := by
  have hw := Nat.succ_le_of_lt (Nat.two_pow_pos (wordBits s))
  refine (Nat.add_le_add (word_width h) (Nat.add_le_add (Nat.add_le_add hw hw) (Nat.zero_le (2 ^ wordBits s)))).trans_eq ?_
  rw [pow_add, show (2 ^ 2 : ℕ) = 4 from rfl, Nat.mul_succ _ 3, Nat.mul_succ _ 2, Nat.mul_succ _ 1, Nat.mul_one, ← Nat.add_assoc (2 ^ wordBits s) (2 ^ wordBits s + 2 ^ wordBits s) (2 ^ wordBits s), ← Nat.add_assoc (2 ^ wordBits s) (2 ^ wordBits s) (2 ^ wordBits s)]
theorem time_width (h : p ≤ s) : horizon p + 3 ≤ 2^timeBits s := by
  have g : grammarSize p ≤ grammarSize s := by unfold grammarSize; gcongr
  have w : cutoff p p+1 ≤ 2^(wordBits s+1) := (Nat.add_le_add (word_width h) (Nat.succ_le_of_lt (Nat.two_pow_pos (wordBits s)))).trans_eq ((Nat.mul_two _).symm.trans (pow_succ 2 _).symm)
  let d := 2 + grammarSize s + grammarSize s + (wordBits s + 1)
  have l : horizon p ≤ 2^d := by unfold d horizon fuel; rw [pow_add,pow_add _ (2+grammarSize s),pow_add _ 2]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (g.trans Nat.lt_two_pow_self.le)) (Nat.pow_le_pow_right (by decide) g)) w
  have hw := Nat.succ_le_of_lt (Nat.two_pow_pos d)
  refine (Nat.add_le_add l (Nat.add_le_add (Nat.add_le_add hw hw) hw)).trans_eq ?_
  change 2 ^ d + (2 ^ d + 2 ^ d + 2 ^ d) = 2 ^ (d + 2)
  rw [Nat.pow_add 2 d 2, show (2 ^ 2 : ℕ) = 4 from rfl, Nat.mul_succ _ 3, Nat.mul_succ _ 2, Nat.mul_succ _ 1, Nat.mul_one, ← Nat.add_assoc (2 ^ d) (2 ^ d + 2 ^ d) (2 ^ d), ← Nat.add_assoc (2 ^ d) (2 ^ d) (2 ^ d)]
theorem depth (h : p ≤ s) : digits (horizon p+2) ≤ timeBits s := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero (horizon p + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (horizon p + 2)) (time_width h))
theorem mod_width (h : p ≤ s) : last s (horizon p) ≤ 2^modBits s := by
  rw [last,modBits,pow_add,pow_add]; exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul Nat.lt_two_pow_self.le ((Nat.le_succ (horizon p + 2)).trans (time_width h)))
theorem vertices_fit {Q : Type} {n : ℕ} (h : p ≤ s) (l : n ≤ cutoff p p) (q : Fits Q s) : Fits (Vertex Q n (horizon p)) (vertexBits s) :=
  let i : Fits (Fin (n+1)) (wordBits s+2) := Fits.fin ((Nat.add_le_add_right l 1).trans ((Nat.le_succ _).trans (extent h)))
  let j : Fits (Fin (horizon p+1)) (timeBits s) := Fits.fin (Nat.le_trans (Nat.le_succ _) ((Nat.le_succ _).trans (time_width h)))
  (i.pair (q.pair j)).option.option
theorem code_fit {A : Type} (h : p ≤ s) (a : Fits A s) : Fits (Candidate A p) (codeBits s) := by
  have f := Fits.fin (extent h)
  refine ((((a.option.array (slots p)).pair f).option.array (slots p))).mono ?_
  have := slots_mono h
  unfold codeBits
  gcongr
end Space   end Woca   end   section   namespace Woca.Space.Process
variable {X : Type} (p : Process X)
def drive : ℕ → p.State → Option X :=
  Nat.rec (fun _ => none) (fun _ rec s => Sum.casesOn (p.step s) some rec)
end Process   end Space   end Woca   end   section   namespace Woca.Space
abbrev Bits (a : ℕ) := Fin (2^a)
structure Codec (X : Type) (a : ℕ) where
  put : X → Bits a
  get : Bits a → Option X
  ok : ∀ x, get (put x) = some x
namespace Codec
variable {a b n : ℕ} {X Y : Type}
def fin (h : n ≤ 2^a) : Codec (Fin n) a where
  put := Fin.castLE h
  get i := if g : i.val < n then some ⟨i.val,g⟩ else none
  ok i := by simp
def pad (c : Codec X a) (h : a ≤ b) : Codec X b where
  put x := (fin (Nat.pow_le_pow_right (by decide) h)).put (c.put x)
  get i := ((fin (Nat.pow_le_pow_right (by decide) h)).get i).bind c.get
  ok x := by rw [Codec.ok]; exact c.ok x
def unit : Codec Unit 0 := ⟨fun _ => 0,fun _ => some (),by rintro ⟨⟩; rfl⟩
def bool : Codec Bool 1 := ⟨finTwoEquiv.symm,fun i => some (finTwoEquiv i),by simp⟩
def scalar (lo : 2 ≤ n) (hi : n ≤ 2^a) : Codec (ZMod n) a :=
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) lo)⟩
  ⟨fun x => ⟨x.val,(ZMod.val_lt x).trans_le hi⟩,
    fun i => some (i.val : ZMod n),fun x => congrArg some (ZMod.natCast_zmod_val x)⟩
def join (a b : ℕ) : Bits a × Bits b ≃ Bits (a+b) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 a b).symm)
def sigma {T : X → Type} (c : Codec X a) (d : ∀ x, Codec (T x) b) :
    Codec (Σ x, T x) (a+b) where
  put x := join a b (c.put x.1,(d x.1).put x.2)
  get i :=
    let r := (join a b).symm i
    (c.get r.1).bind fun x => ((d x).get r.2).map fun y => ⟨x,y⟩
  ok := by rintro ⟨x,y⟩; simp [Codec.ok]
def pair (c : Codec X a) (d : Codec Y b) : Codec (X × Y) (a+b) where
  put x := join a b (c.put x.1,d.put x.2)
  get i :=
    let r := (join a b).symm i
    (c.get r.1).bind fun x => (d.get r.2).map fun y => (x,y)
  ok := by rintro ⟨x,y⟩; simp [Codec.ok]
def tag (a : ℕ) : Bits a ⊕ Bits a ≃ Bits (a+1) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ,mul_two]))
def sum (c : Codec X a) (d : Codec Y a) : Codec (X ⊕ Y) (a+1) where
  put x := tag a (Sum.map c.put d.put x)
  get i := match (tag a).symm i with
    | .inl u => (c.get u).map Sum.inl
    | .inr v => (d.get v).map Sum.inr
  ok := by intro x; cases x <;> simp [Codec.ok]
end Codec   namespace Process
variable {X Y Z : Type} {a b c : ℕ}
def bindCodec {p : Process X} {q : X → Process Y} (l : Codec p.State a) (x : Codec X b) (r : ∀ i, Codec (q i).State a) : Codec (p.bind q).State (b+a+1) :=
  (l.pad (Nat.le_add_left ..)).sum (x.sigma r)
def scanCodec {e : Order X} {body : X → Process Y} {z : Z} {op : Z → Y → Z} (index : Fits X a) (acc : Codec Z b) (child : ∀ x, Codec (body x).State c) : Codec (scan e body z op).State (a+b+c+2) :=
  let h := index.count e
  let j : Codec (Fin (e.count+1)) (a+1) := Codec.fin ((Nat.add_le_add h (Nat.succ_le_of_lt (Nat.two_pow_pos a))).trans_eq ((Nat.mul_two (2 ^ a)).symm.trans (pow_succ 2 a).symm))
  let i := Codec.fin h
  ((j.pair acc).pad ((Nat.le_add_right (a + 1 + b) c).trans_eq ((congrArg (· + c) (Nat.add_right_comm a 1 b)).trans (Nat.add_right_comm (a + b) 1 c)))).sum ((i.sigma (T := fun r => Z × (body (e.atIndex r)).State) fun _ => acc.pair (child _)).pad ((Nat.add_assoc a b c).symm.le.trans (Nat.le_add_right (a + b + c) 1)))
def binary (p : Process X) (c : Codec p.State a) : Process X where
  State := Bits a
  start := c.put p.start
  step u := Sum.map id c.put (p.step ((c.get u).getD p.start))
end Process   end Space   end Woca   end   section   namespace Woca.Space   open Machine Succinct Process   namespace Process
variable {V : Type} [DecidableEq V] {m : ℕ} {a b c : ℕ}
theorem powerCodec_zero_eq_unit (e : Order V) (entry : V → V → Process (ZMod m)) (t : ℕ) (i j : V) (h : t = 0) : Unit = (power e entry 0 t i j).State := by
  rw [power, ite_eq_left h]; rfl
theorem powerCodec_zero_eq_entry (e : Order V) (entry : V → V → Process (ZMod m)) (t : ℕ) (i j : V) (h : ¬ t = 0) : (entry i j).State = (power e entry 0 t i j).State := by
  rw [power, ite_eq_right h]
theorem powerCodec_step_le (a b c d : ℕ) : a + b + (b + (c + d * (a + 2 * b + 3)) + 1) + 2 ≤ c + (d + 1) * (a + 2 * b + 3) := by
  apply Nat.le_of_eq
  rw [Nat.add_mul d 1, Nat.one_mul, ← Nat.add_assoc c (d * (a + 2 * b + 3)), Nat.two_mul b, Nat.add_comm b (c + d * _), Nat.add_assoc (c + d * _) b 1, ← Nat.add_assoc (a + b) (c + d * _) (b + 1), Nat.add_comm (a + b) (c + d * _), Nat.add_assoc (c + d * _ + (a + b)) (b + 1) 2, Nat.add_assoc (c + d * _) (a + b) ((b + 1) + 2), Nat.add_assoc b 1 2, Nat.add_assoc a b (b + (1 + 2)), ← Nat.add_assoc b b (1 + 2), ← Nat.add_assoc a (b + b) (1 + 2)]
def powerCodec (e : Order V) (entry : V → V → Process (ZMod m)) (index : Fits V a) (scalar : Codec (ZMod m) b) (base : ∀ i j, Codec (entry i j).State c) : (d t : ℕ) → (i j : V) → Codec (power e entry d t i j).State (c+d*(a+2*b+3)) :=
  Nat.rec
    (fun t i j =>
      if h : t = 0 then
        @Eq.ndrec Type Unit (fun T => Codec T (c + 0 * (a + 2 * b + 3)))
          (Codec.unit.pad (Nat.zero_le _))
          (power e entry 0 t i j).State (powerCodec_zero_eq_unit e entry t i j h)
      else
        @Eq.ndrec Type (entry i j).State (fun T => Codec T (c + 0 * (a + 2 * b + 3)))
          ((base i j).pad (Nat.le_add_right c _))
          (power e entry 0 t i j).State (powerCodec_zero_eq_entry e entry t i j h))
    (fun d rec t i j =>
      let n := c + d * (a + 2 * b + 3)
      let sub (v : V) : Codec (multiply (power e entry d (t / 2) i v)
          (power e entry d (t - t / 2) v j)).State (b + n + 1) :=
        bindCodec (p := power e entry d (t / 2) i v)
          (q := fun x => (power e entry d (t - t / 2) v j).map (x * ·))
          (rec (t / 2) i v) scalar
          (fun _ => rec (t - t / 2) v j)
      (scanCodec (e := e) (z := (0 : ZMod m)) (op := (· + ·))
        (body := fun v => multiply (power e entry d (t / 2) i v) (power e entry d (t - t / 2) v j))
        index scalar sub).pad (powerCodec_step_le a b c d))
structure Packing {X : Type} (p : Process X) (a : ℕ) where
  data : Codec p.State a
def level (e : Order V) (entry : V → V → Process (ZMod m)) (index : Fits V a) (scalar : Codec (ZMod m) b) (base : ∀ i j, Codec (entry i j).State c) (d t : ℕ) (i j : V) {k : ℕ} (h : c+d*(a+2*b+3) ≤ k)
    (f : ZMod m → Bool) : Packing ((power e entry d t i j).map f) k :=
  ⟨(powerCodec e entry index scalar base d t i j).pad h⟩
def everyPacking {X : Type} {e : Order X} {body : X → Process Bool} (index : Fits X a) (child : ∀ x, Packing (body x) b) : Packing (every e body) (a+1+b+2) :=
  ⟨scanCodec index Codec.bool (fun x => (child x).data)⟩
def branchCodec {a : ℕ} (P : Prop) [Decidable P] (u : Process Bool) (c : P → Packing u a) : Packing (if P then u else give true) a := by
  split
  · exact c (by assumption)
  exact ⟨Codec.unit.pad (Nat.zero_le _)⟩
end Process
variable {A Q E : Type} [DecidableEq A] [DecidableEq Q] [Fintype Q] [Fintype E] [Fintype A] (B : Machine (Option A) Q E ℚ) (T : Tables A Q E) {p n d : ℕ}
def oneCodec (hp : p ≤ input B) (hn : n ≤ cutoff p p) (lo : 2 ≤ d) (hi : d ≤ last (input B) (horizon p)) (f : ℕ → Option A) : Packing (oneTest B T n (horizon p) f d) (entryBits (input B)) := by
  let s := input B
  have index : Fits Q s := ⟨inferInstance,(state_size B).trans Nat.lt_two_pow_self.le⟩
  have slot : Fits (Slot Q E) s := ⟨inferInstance,(table_size B).trans Nat.lt_two_pow_self.le⟩
  let scalar := Codec.scalar lo (hi.trans (mod_width hp))
  let base (i j : Vertex Q n (horizon p)) :
      Codec (leaf B T n (horizon p) f d i j).State (s+modBits s+2) :=
    scanCodec (c := 0) (e := T.states.choices T.edges)
      (body := fun a => give (if B.arc f i a = some j then (B.scaled a : ZMod d) else 0))
      (z := (0 : ZMod d)) (op := (· + ·)) slot scalar fun _ => Codec.unit
  exact level (T.states.vertices n (horizon p)) (leaf B T n (horizon p) f d)
    (vertices_fit hp hn index) scalar base (digits (horizon p+2)) (horizon p+2) none
    (some none) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (depth hp)) _) (fun x => decide (x=0))
def testCodec (hp : p ≤ input B) (x : Candidate A p) : Packing (testCode B T x) (modBits (input B)+1+entryBits (input B)+2) := by
  unfold testCode
  dsimp only
  apply branchCodec
  intro l
  have index : Fits (Fin (last (input B) (horizon p)-1)) (modBits (input B)) :=
    Fits.fin ((Nat.sub_le _ _).trans (mod_width hp))
  apply everyPacking index
  intro j
  exact oneCodec B T hp l (Nat.le_add_left 2 j.val) ((Nat.add_le_add_right j.isLt 1).trans_eq (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))))) _
def searchCodec (hp : p ≤ input B) : Packing (search B T p) (registerBits (input B)) := by
  have alphabet : Fits A (input B) := ⟨inferInstance,(letter_size B).trans Nat.lt_two_pow_self.le⟩
  exact everyPacking (code_fit hp alphabet) (testCodec B T hp)
end Space   end Woca   end   section   namespace Woca.Space   open Machine Succinct Process
structure Binary (k : ℕ) where
  start : Bits k
  tick : Bits k → Bool ⊕ Bits k
namespace Binary
variable {k : ℕ}
def ofPacking {p : Process Bool} (f : Packing p k) : Binary k :=
  ⟨(p.binary f.data).start,(p.binary f.data).step⟩
def machine (b : Binary k) : Process Bool := ⟨Bits k,b.start,b.tick⟩
def execute (b : Binary k) := b.machine.drive (2^k) b.start
def Decides (b : Binary k) (P : Prop) :=
  ∃ y, b.machine.Returns y ∧ b.execute = some y ∧ (y=true ↔ P)
end Binary
variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D] [DecidableEq Q] [DecidableEq S] (B : Machine (Option A) Q E ℚ) (C : Machine (Option A) S D ℚ) (t : Tables A Q E) (u : Tables A S D)
omit [DecidableEq Q] [DecidableEq S] in
theorem sum_size : Fintype.card Q + Fintype.card S ≤ input (B.difference C) := by
  simpa only [Fintype.card_sum] using state_size (B.difference C)
def compare [DecidableEq A] : Binary (registerBits (input (B.difference C))) :=
  Binary.ofPacking (searchCodec (B.difference C) (t.merge u) (sum_size B C))
end Space   end Woca   end   section   namespace Woca.Counter   open Relation
inductive Prog (I : Type)
  | skip
  | atom (i : I)
  | seq (p q : Prog I)
  | alt (p q : Prog I)
  | star (p : Prog I)
end Counter   end Woca   end   section   namespace Woca.Counter
inductive Op
  | inc | dec | zero
  deriving DecidableEq
instance opType : Fintype Op :=
  ⟨{.inc,.dec,.zero},fun x => by cases x <;> simp⟩
abbrev Code := Prog (ℕ × Op)
def inc (i : ℕ) : Code := .atom (i,.inc)
def dec (i : ℕ) : Code := .atom (i,.dec)
def zero (i : ℕ) : Code := .atom (i,.zero)
end Counter   end Woca   end   section   namespace Woca.Counter   open Relation
abbrev Letter := Bool × Op
end Counter   end Woca   end   section   namespace Woca.Counter
structure Control (Q : Type) where
  start : Q
  next : Q → Letter → Q
  accept : Q → Bool
end Counter   end Woca   end   section   namespace Woca.Counter   open Finset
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
end Device
def unionDevice (D : Bool → Device A Q) : Device A (Bool × Q) where
  start := (false,(D false).start)
  step q s a :=
    let e := (D q.1).step q.2 s a
    ((q.1,e.1),e.2)
  safe q a := (D q.1).safe q.2 a
  final q := !((D q.1).final q.2)
def both [DecidableEq Q] (D : Bool → Device A Q) :=
  (unionDevice D).acceptor (fun q => decide (q.2 = (D q.1).start))
def universal (A : Type) : Acceptor A Unit (Unit × Bool × A) :=
  Device.acceptor ⟨(),fun _ _ _ => ((),.stay),fun _ _ => by decide,fun _ => true⟩ (fun _ => true)
end Counter   end Woca   end   section   namespace Woca.Counter
def allowed : Op → Bool → Bool
  | .inc, _ => true
  | .dec, s => s
  | .zero, s => !s
def motion : Op → Move
  | .inc => .up
  | .dec => .down
  | .zero => .stay
def legalFor (a : Letter) (i s : Bool) : Bool := if i = a.1 then allowed a.2 s else true
def localMove (a : Letter) (i : Bool) := if i = a.1 then motion a.2 else Move.stay
abbrev Input := Option Letter
abbrev State (Q : Type) (n : ℕ) := Option (Q × Fin (n+1))
variable {Q : Type} (d : Control Q) (n : ℕ)
def nextState (i : Bool) (s : State Q n) (b : Bool) (u : Input) : State Q n × Move :=
  Option.casesOn s (none,.stay) fun qk =>
    Option.casesOn u
      (if qk.2.val = 0 then (none,.stay)
       else (some (qk.1,⟨qk.2.val-1,Nat.lt_of_le_of_lt (Nat.sub_le qk.2.val 1) qk.2.isLt⟩),
             if i then .stay else .up))
      fun a =>
        if qk.2.val = 0 ∧ legalFor a i b then (some (d.next qk.1 a,qk.2),localMove a i)
        else (none,.stay)
def checker (i : Bool) : Device Input (State Q n) where
  start := some (d.start,⟨n,Nat.lt_succ_self n⟩)
  step := nextState d n i
  final u := match u with
    | none => false
    | some (q,k) => decide (k.val = 0) && d.accept q
  safe := by
    rintro (_|⟨q,k⟩) (_|⟨b,o⟩) <;> simp [nextState]
    · split <;> cases i <;> simp
    split
    · rename_i h
      by_cases e : i = b
      · subst i; cases o <;> simp_all [legalFor,allowed,localMove,motion]
      simp [localMove,e]
    simp
end Counter   end Woca   end   section   namespace Woca.Counter   open Encodable
variable {Q : Type} (d : Control Q) (n : ℕ)
def Bounded {A S E : Type} (B : Acceptor A S E) (c : ℕ) :=
  ∀ w, Finite (B.Paths w) ∧ Nat.card (B.Paths w) ≤ c
def historyUnion [DecidableEq Q] := both (checker d n)
theorem ambiguity_two (c : ℕ) (hc : 2 ≤ c) : ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (d : Control Q), (∀ n, Bounded (historyUnion d n) c ∧ Bounded (universal Input) c) ∧
      ¬ ComputablePred (fun n => (historyUnion d n).language = (universal Input).language) := by sorry
end Counter   end Woca   end   section   namespace Woca   namespace Acceptor
variable {A Q E R D : Type} [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype A] [LinearOrder A]
theorem grammar_witness (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) R D) (h : B.UniqueTrees) (g : C.UniqueTrees) (ne : B.generated ≠ C.generated) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, ¬ (B.generated w ↔ C.generated w) ∧ w.length ≤ cutoff p p ∧
      (∀ v, key v < key w → (B.generated v ↔ C.generated v)) ∧
      ∃ r c, Description (block p p) w r c ∧ r ≤ budget p p ∧ c ≤ 3*budget p p := by sorry
end Acceptor   namespace Counter
variable {A Q E : Type}
def TreeBound (B : Acceptor (Option A) Q E) (c : ℕ) :=
  ∀ w, Finite (B.parses w) ∧ Nat.card (B.parses w) ≤ c
theorem grammar_ambiguity_two (c : ℕ) (hc : 2 ≤ c) : ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (d : Control S), (∀ n, TreeBound (historyUnion d n).reading c ∧ TreeBound (universal Input).reading c) ∧ ¬ ComputablePred (fun n =>
        (historyUnion d n).reading.generated = (universal Input).reading.generated) := by sorry
end Counter   end Woca   end   section   namespace Woca.Acceptor   open Space
variable {A Q E S D : Type}
def supplied (B : Acceptor (Option A) Q E) (w : List A) := (B.trees w).Nonempty
def UniqueSupplied (B : Acceptor (Option A) Q E) := ∀ w, (B.trees w).Subsingleton
end Acceptor   end Woca   end   section   namespace Woca.Space   open Polynomial Machine Finset Succinct
variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D] (B : Machine (Option A) Q E ℚ)
def binarySize :=
  Fintype.card A + Fintype.card Q + Fintype.card (Slot Q E) +
    (∑ i, (digits (B.original i).den + digits (B.original i).num.natAbs)) + 1
end Space   end Woca   end   section   namespace Woca.Space   open Machine Finset
def numbered (a q e : ℕ) : Tables (Fin a) (Fin q) (Fin e) :=
  ⟨Order.fin a,Order.fin q,Order.fin e⟩
def solve {a q e r f : ℕ} (B : Machine (Option (Fin a)) (Fin q) (Fin e) ℚ) (C : Machine (Option (Fin a)) (Fin r) (Fin f) ℚ) :=
  compare B C (numbered a q e) (numbered a r f)
theorem uniform_rational : ∃ P : Polynomial ℕ, ∀ {a q e r f : ℕ} (B : Machine (Option (Fin a)) (Fin q) (Fin e) ℚ) (C : Machine (Option (Fin a)) (Fin r) (Fin f) ℚ), B.FiniteSuccess → C.FiniteSuccess →
      registerBits (input (B.difference C)) ≤ P.eval (binarySize B + binarySize C) ∧
      (solve B C).Decides (B.silentValue = C.silentValue) := by sorry
variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]
def tableSize (A Q E : Type) [Fintype A] [Fintype Q] [Fintype E] :=
  Fintype.card A + Fintype.card Q + 3 * Fintype.card (Slot Q E) + 1
theorem uniform_unambiguous : ∃ P : Polynomial ℕ, ∀ {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D] [LinearOrder A] [DecidableEq Q] [DecidableEq S] (B : Acceptor (Option A) Q E) (C : Acceptor (Option A) S D)
      (t : Tables A Q E) (u : Tables A S D),
      registerBits (input (B.unitWeight.difference C.unitWeight)) ≤
          P.eval (tableSize A Q E + tableSize A S D) ∧
      (B.UniquePaths → C.UniquePaths →
        (compare B.unitWeight C.unitWeight t u).Decides (B.silentLanguage = C.silentLanguage)) ∧
      (B.UniqueTrees → C.UniqueTrees →
        (compare B.unitWeight C.unitWeight t u).Decides (B.generated = C.generated)) ∧
      (B.ZeroEnd → C.ZeroEnd → B.UniqueSupplied → C.UniqueSupplied →
        (compare B.unitWeight C.unitWeight t u).Decides (B.supplied = C.supplied)) := by sorry
end Space   end Woca   end
