module
public import Woca.Runtime

@[expose] public section
namespace Woca.Space

abbrev Bits (a : ℕ) := Fin (2^a)

/-- Binary format for a register file, with a partial decoder for spare codes. -/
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

end Codec
namespace Process
variable {X Y Z : Type} {a b c : ℕ}

def bindCodec {p : Process X} {q : X → Process Y} (l : Codec p.State a)
    (x : Codec X b) (r : ∀ i, Codec (q i).State a) :
    Codec (p.bind q).State (b+a+1) :=
  (l.pad (Nat.le_add_left ..)).sum (x.sigma r)

def scanCodec {e : Order X} {body : X → Process Y} {z : Z} {op : Z → Y → Z}
    (index : Fits X a) (acc : Codec Z b) (child : ∀ x, Codec (body x).State c) :
    Codec (scan e body z op).State (a+b+c+2) :=
  let h := index.count e
  let j : Codec (Fin (e.count+1)) (a+1) := Codec.fin ((Nat.add_le_add h (Nat.succ_le_of_lt (Nat.two_pow_pos a))).trans_eq ((Nat.mul_two (2 ^ a)).symm.trans (pow_succ 2 a).symm))
  let i := Codec.fin h
  ((j.pair acc).pad ((Nat.le_add_right (a + 1 + b) c).trans_eq ((congrArg (· + c) (Nat.add_right_comm a 1 b)).trans (Nat.add_right_comm (a + b) 1 c)))).sum ((i.sigma (T := fun r => Z × (body (e.atIndex r)).State) fun _ => acc.pair (child _)).pad ((Nat.add_assoc a b c).symm.le.trans (Nat.le_add_right (a + b + c) 1)))

/-- Execute one transition on packed bits, with unused codes reset to the start. -/
def binary (p : Process X) (c : Codec p.State a) : Process X where
  State := Bits a
  start := c.put p.start
  step u := Sum.map id c.put (p.step ((c.get u).getD p.start))

theorem binary_run {p : Process X} {x : X} (c : Codec p.State a) (h : p.Returns x) :
    (p.binary c).Returns x := by
  suffices ∀ s y, p.Run s y → (p.binary c).Run (c.put s) y from this _ _ h
  intro s y r
  induction r with
  | done e => exact .done (by simp [binary,Codec.ok,e])
  | next e _ ih => exact .next (by simp [binary,Codec.ok,e]) ih

end Process
end Woca.Space
