module
public import Woca.Context

@[expose] public section

namespace Woca
open Finset Module Submodule
noncomputable section

inductive Move
  | down | stay | up
  deriving DecidableEq

def Move.next : Move → ℕ → ℕ
  | .down, h => h-1
  | .stay, h => h
  | .up, h => h+1

theorem Move.bounds (m : Move) (h : ℕ) : m.next h ≤ h+1 ∧ h ≤ m.next h + 1 := by
  cases m <;> simp [Move.next] <;> omega

theorem Move.shift (m : Move) {h : ℕ} (pos : 0 < h) (d : ℕ) :
    m.next (h+d) = m.next h + d := by
  cases m <;> simp [Move.next] <;> omega

/-- E indexes distinct edges, so even coincident transitions remain separate.
The test is true for positive height. -/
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
variable {A Q E F : Type*} 
variable (B : Machine A Q E F)
open scoped Classical

def enabled (a : A) (q : Q) (h : ℕ) (e : E) : Prop :=
  B.src e = q ∧ B.letter e = a ∧ B.test e = decide (0 < h) ∧
    (B.move e = .down → 0 < h)

theorem enabled_shift (a : A) (q : Q) {h : ℕ} (pos : 0 < h) (d : ℕ) (e : E) :
    B.enabled a q (h+d) e ↔ B.enabled a q h e := by
  simp [enabled,pos,show 0 < h+d by omega]

variable [Field F] [Fintype E]
variable {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

def atConf (q : Q) (h : ℕ) : (Q → ℕ → M) →ₗ[F] M where
  toFun f := f q h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Backward evaluation. Each step sums the contributions of all legal edge choices. -/
def run : List A → (Q → ℕ → M) →ₗ[F] (Q → ℕ → M)
  | [] => LinearMap.id
  | a::w => LinearMap.pi fun q => LinearMap.pi fun h =>
      ∑ e ∈ univ.filter (B.enabled a q h), B.weight e •
        ((atConf (F := F) (M := M) (B.dst e) ((B.move e).next h)).comp (run w))

theorem run_cons (a : A) (w : List A) (g : Q → ℕ → M) (q : Q) (h : ℕ) :
    B.run (a::w) g q h =
    ∑ e ∈ univ.filter (B.enabled a q h), B.weight e •
      B.run w g (B.dst e) ((B.move e).next h) := by
  simp only [run, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]; rfl

theorem run_append (x y : List A) (g : Q → ℕ → M) :
    B.run (x ++ y) g = B.run x (B.run y g) := by
  induction x with
  | nil => simp [run]
  | cons a w ih => funext q h; rw [List.cons_append,run_cons,ih,run_cons]

theorem run_map (φ : M →ₗ[F] N) (w : List A) (g : Q → ℕ → M) (q : Q) (h : ℕ) :
    φ (B.run w g q h) = B.run w (fun s i => φ (g s i)) q h := by
  induction w generalizing q h with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons, run_cons, map_sum]
    exact sum_congr rfl fun e _ => by rw [map_smul, ih]

def finish (q : Q) (h : ℕ) := B.final q (decide (0 < h))

variable [Fintype Q]

def start : (Q → ℕ → M) →ₗ[F] M :=
  ∑ q, B.init q • atConf (F := F) (M := M) q 0

omit [Fintype E] in
theorem start_sum (g : Q → ℕ → M) :
    B.start g = ∑ q, B.init q • g q 0 := by
  simp [start,LinearMap.sum_apply,atConf]

def value (w : List A) := B.start (B.run w B.finish)

def tailValue (q : Q) (h : ℕ) (w : List A) := B.run w B.finish q h

def observe (q : Q) (h : ℕ) (U : Submodule F (List A → F)) :=
  U.mkQ (B.tailValue q h)

def propagate : (Q → ℕ → M) →ₗ[F] (List A → M) :=
  LinearMap.pi fun x => B.start.comp (B.run x)

theorem context_eq (U : Submodule F (List A → F)) (v : List A) :
    ctx B.value U v = B.propagate (B.run v (fun q h => B.observe q h U)) := by
  funext x
  change U.mkQ (fun y => B.value (x ++ v ++ y)) = B.start (B.run x _)
  rw [← run_append, start_sum]
  simp only [observe, ← run_map, ← map_smul, ← map_sum]
  apply congrArg U.mkQ
  funext y
  simp only [value,run_append,start_sum,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun q _ => by
    have e := B.run_map (LinearMap.proj y) x (B.run v B.tailValue) q 0
    simp only [LinearMap.proj_apply] at e
    rw [e]
    suffices B.run v (B.run y B.finish) = (fun s i => B.run v B.tailValue s i y) by rw [this]
    funext s h
    exact (B.run_map (LinearMap.proj y) v B.tailValue s h).symm

/-- All suffix functions accessible from a low configuration. -/
def boundary (L : ℕ) : Submodule F (List A → F) :=
  span F (Set.range fun i : Q × Fin (2*L+1) => B.tailValue i.1 i.2)

instance boundary_finite (L : ℕ) : Module.Finite F (B.boundary L) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

def output (L : ℕ) (q : Q) (h : ℕ) := B.observe q h (B.boundary L)

omit [Fintype Q] in
theorem low_zero (L : ℕ) (w : List A) (q : Q) (h : ℕ) (low : h+w.length ≤ 2*L) :
    B.run w (B.output L) q h = 0 := by
  induction w generalizing q h with
  | nil =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact subset_span ⟨(q,⟨h,by omega⟩),rfl⟩
  | cons a w ih =>
    rw [run_cons]
    apply sum_eq_zero
    intro e _
    rw [ih _ _ (by have := (B.move e).bounds h; rw [List.length_cons] at low; omega),smul_zero]

/-- A column is indexed by terminal state and endpoint height for a
reference start at L+1. Its argument is the extra starting height. -/
def column (L : ℕ) (i : Q × Fin (2*L+1)) (d : ℕ) :=
  B.output L i.1 (i.2.val+1+d)

omit [Fintype Q] in
theorem high_span (L : ℕ) (w : List A) (q : Q) (h : ℕ)
    (pos : w.length < h) (cap : h+w.length ≤ 2*L+1) :
    (fun d => B.run w (B.output L) q (h+d)) ∈ span F (Set.range (B.column L)) := by
  induction w generalizing q h with
  | nil =>
    have he : h-1+1 = h := by omega
    apply subset_span
    refine ⟨(q,⟨h-1,by omega⟩),?_⟩
    funext d
    simp [column,run,he]
  | cons a w ih =>
    rw [List.length_cons] at pos cap
    have ph : 0 < h := by omega
    have e1 : (fun d => B.run (a :: w) (B.output L) q (h+d)) =
        ∑ e ∈ univ.filter (B.enabled a q h), B.weight e •
          (fun d => B.run w (B.output L) (B.dst e) ((B.move e).next h + d)) := by
      funext d
      have same : B.enabled a q (h+d) = B.enabled a q h :=
        funext fun e => propext (B.enabled_shift a q ph d e)
      simp only [run_cons, Finset.sum_apply, Pi.smul_apply, Move.shift _ ph, same]
    rw [e1]
    apply Submodule.sum_mem
    intro e _
    have := (B.move e).bounds h
    exact smul_mem _ _ (ih _ _ (by omega) (by omega))

def injectState (L : ℕ) (q : Q) : (ℕ → M) →ₗ[F] (Q → ℕ → M) where
  toFun g s h := if s = q ∧ L < h then g (h-(L+1)) else 0
  map_add' f g := by funext s h; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext s h; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

def family (L : ℕ) (i : Q × Q × Fin (2*L+1)) :=
  B.propagate (injectState (F := F) L i.1 (B.column L i.2))

theorem context_span (L : ℕ) (w : List A) (hw : w.length ≤ L) :
    ctx B.value (B.boundary L) w ∈ span F (Set.range (B.family L)) := by
  let g := B.run w (B.output L)
  have split : g = ∑ q, injectState (F := F) L q (fun d => g q (L+1+d)) := by
    funext s h
    simp only [Finset.sum_apply,injectState,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases pos : L < h
    · simp [pos,show L+1+(h-(L+1)) = h by omega]
    · simp [pos,g,B.low_zero L w s h (by omega)]
  rw [context_eq]
  change B.propagate g ∈ _
  rw [split, map_sum]
  apply Submodule.sum_mem
  intro q _
  have ht := B.high_span L w q (L+1) (by omega) (by omega)
  let φ := (B.propagate (M := (List A → F) ⧸ B.boundary L)).comp (injectState L q)
  have hs : span F (Set.range (B.column L)) ≤
      (span F (Set.range (B.family L))).comap φ := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨(q,i),rfl⟩
  exact hs ht

/-- Lemma 4 in real time, for every block radius. -/
theorem realtime_quotient (L : ℕ) :
    ∃ U : Submodule F (List A → F), Module.Finite F U ∧
      finrank F U ≤ Fintype.card Q * (2*L+1) ∧
      finrank F (contexts B.value U L) ≤ (Fintype.card Q)^2 * (2*L+1) := by
  refine ⟨B.boundary L,inferInstance,?_,?_⟩
  · unfold boundary
    apply (finrank_range_le_card _).trans
    simp
  · have sub : contexts B.value (B.boundary L) L ≤ span F (Set.range (B.family L)) := by
      apply span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact B.context_span L w hw
    have := Module.Finite.span_of_finite F (Set.finite_range (B.family L))
    apply (Submodule.finrank_mono sub).trans
    apply (finrank_range_le_card _).trans
    simp [sq, Nat.mul_assoc]

end Machine
end
end Woca
