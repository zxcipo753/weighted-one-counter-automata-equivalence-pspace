module
public import Woca.Coding

@[expose] public section
namespace Woca.Space
open Machine Succinct Process

namespace Process
variable {V : Type} [DecidableEq V] {m : ℕ} {a b c : ℕ}

theorem powerCodec_zero_eq_unit (e : Order V) (entry : V → V → Process (ZMod m))
    (t : ℕ) (i j : V) (h : t = 0) :
    Unit = (power e entry 0 t i j).State := by
  rw [power, ite_eq_left h]; rfl

theorem powerCodec_zero_eq_entry (e : Order V) (entry : V → V → Process (ZMod m))
    (t : ℕ) (i j : V) (h : ¬ t = 0) :
    (entry i j).State = (power e entry 0 t i j).State := by
  rw [power, ite_eq_right h]

theorem powerCodec_step_le (a b c d : ℕ) :
    a + b + (b + (c + d * (a + 2 * b + 3)) + 1) + 2 ≤ c + (d + 1) * (a + 2 * b + 3) := by
  apply Nat.le_of_eq
  rw [Nat.add_mul d 1, Nat.one_mul, ← Nat.add_assoc c (d * (a + 2 * b + 3)), Nat.two_mul b, Nat.add_comm b (c + d * _), Nat.add_assoc (c + d * _) b 1, ← Nat.add_assoc (a + b) (c + d * _) (b + 1), Nat.add_comm (a + b) (c + d * _), Nat.add_assoc (c + d * _ + (a + b)) (b + 1) 2, Nat.add_assoc (c + d * _) (a + b) ((b + 1) + 2), Nat.add_assoc b 1 2, Nat.add_assoc a b (b + (1 + 2)), ← Nat.add_assoc b b (1 + 2), ← Nat.add_assoc a (b + b) (1 + 2)]

def powerCodec (e : Order V) (entry : V → V → Process (ZMod m))
    (index : Fits V a) (scalar : Codec (ZMod m) b)
    (base : ∀ i j, Codec (entry i j).State c) :
    (d t : ℕ) → (i j : V) → Codec (power e entry d t i j).State (c+d*(a+2*b+3)) :=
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

def level (e : Order V) (entry : V → V → Process (ZMod m))
    (index : Fits V a) (scalar : Codec (ZMod m) b)
    (base : ∀ i j, Codec (entry i j).State c)
    (d t : ℕ) (i j : V) {k : ℕ} (h : c+d*(a+2*b+3) ≤ k)
    (f : ZMod m → Bool) : Packing ((power e entry d t i j).map f) k :=
  ⟨(powerCodec e entry index scalar base d t i j).pad h⟩

def everyPacking {X : Type} {e : Order X} {body : X → Process Bool}
    (index : Fits X a) (child : ∀ x, Packing (body x) b) :
    Packing (every e body) (a+1+b+2) :=
  ⟨scanCodec index Codec.bool (fun x => (child x).data)⟩

def branchCodec {a : ℕ} (P : Prop) [Decidable P] (u : Process Bool)
    (c : P → Packing u a) : Packing (if P then u else give true) a := by
  split
  · exact c (by assumption)
  exact ⟨Codec.unit.pad (Nat.zero_le _)⟩

end Process

variable {A Q E : Type} [DecidableEq A] [DecidableEq Q] [Fintype Q] [Fintype E] [Fintype A]
    (B : Machine (Option A) Q E ℚ) (T : Tables A Q E)
    {p n d : ℕ}

def oneCodec (hp : p ≤ input B) (hn : n ≤ cutoff p p)
    (lo : 2 ≤ d) (hi : d ≤ last (input B) (horizon p)) (f : ℕ → Option A) :
    Packing (oneTest B T n (horizon p) f d) (entryBits (input B)) := by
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

def testCodec (hp : p ≤ input B) (x : Candidate A p) :
    Packing (testCode B T x) (modBits (input B)+1+entryBits (input B)+2) := by
  unfold testCode
  dsimp only
  apply branchCodec
  intro l
  have index : Fits (Fin (last (input B) (horizon p)-1)) (modBits (input B)) :=
    Fits.fin ((Nat.sub_le _ _).trans (mod_width hp))
  apply everyPacking index
  intro j
  exact oneCodec B T hp l (Nat.le_add_left 2 j.val) ((Nat.add_le_add_right j.isLt 1).trans_eq (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))))) _

def searchCodec (hp : p ≤ input B) :
    Packing (search B T p) (registerBits (input B)) := by
  have alphabet : Fits A (input B) := ⟨inferInstance,(letter_size B).trans Nat.lt_two_pow_self.le⟩
  exact everyPacking (code_fit hp alphabet) (testCodec B T hp)

end Woca.Space
