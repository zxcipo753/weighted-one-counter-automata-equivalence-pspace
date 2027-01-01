module
public import Woca.Packed
public import Woca.Embedding

@[expose] public section
namespace Woca.Space
open Machine Succinct Process

/-- Fixed-width writable storage, with one bit of output on termination. -/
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

theorem correct {p : Process Bool} (f : Packing p k) {P : Prop}
    (h : ∃ y, p.Returns y ∧ (y=true ↔ P)) : (ofPacking f).Decides P := by
  obtain ⟨y,r,e⟩ := h
  have t : (ofPacking f).machine.Returns y := binary_run f.data r
  exact ⟨y,t,bounded_time t (Fits.fin le_rfl),e⟩

theorem answer {b : Binary k} {P : Prop} (h : b.Decides P) : b.execute = some true ↔ P := by
  obtain ⟨y,_,r,e⟩ := h
  rw [r,Option.some.injEq,e]

theorem transfer {b : Binary k} {P R : Prop} (h : b.Decides P) (e : P ↔ R) : b.Decides R :=
  (propext e) ▸ h

end Binary

variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]
    [DecidableEq Q] [DecidableEq S] (B : Machine (Option A) Q E ℚ)
    (C : Machine (Option A) S D ℚ) (t : Tables A Q E) (u : Tables A S D)

omit [DecidableEq Q] [DecidableEq S] in
theorem sum_size :
    Fintype.card Q + Fintype.card S ≤ input (B.difference C) := by
  simpa only [Fintype.card_sum] using state_size (B.difference C)

def compare [DecidableEq A] : Binary (registerBits (input (B.difference C))) :=
  Binary.ofPacking (searchCodec (B.difference C) (t.merge u) (sum_size B C))

variable [LinearOrder A]

theorem passes_iff (b : B.FiniteSuccess) (c : C.FiniteSuccess) :
    (∀ x : Candidate A (Fintype.card Q + Fintype.card S), passes (B.difference C) x) ↔
    B.silentValue = C.silentValue := by
  simp only [passes,B.silent_difference C b c]
  constructor
  · intro all
    by_contra ne
    obtain ⟨w,hw,l,r,z,g,hr,hz⟩ := B.silent_bound C b c ne
    obtain ⟨x,eq⟩ := cover g l hr hz
    have p := all x (by rw [← exact_size,eq]; exact l)
    exact hw.1 (eq ▸ p)
  intro e x _
  rw [e,sub_self]; rfl

/-- Theorem 1. A uniform deterministic register algorithm with polynomial
binary storage. The test and all encoders are executable. -/
theorem rational_pspace (b : B.FiniteSuccess) (c : C.FiniteSuccess) :
    (compare B C t u).Decides (B.silentValue = C.silentValue) := by
  apply Binary.correct
  obtain ⟨y,r,e⟩ := search_run (B.difference C) (t.merge u) (B.finite_difference C b c)
    (Fintype.card_sum ..).le
  exact ⟨y,r,e.trans (passes_iff B C b c)⟩

theorem realtime_pspace (M : Machine A Q E ℚ) (N : Machine A S D ℚ) :
    (compare M.reading N.reading t u).Decides (M.value = N.value) := by
  apply Binary.transfer (rational_pspace _ _ t u M.reading_finite N.reading_finite)
  rw [reading_value,reading_value]

end Woca.Space
