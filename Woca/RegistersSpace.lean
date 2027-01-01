module
public import Woca.Succinct
public import Woca.Graph

@[expose] public section
namespace Woca.Space

/-- An explicit order for a read-only table. -/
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

/-- Capacity of typed registers, in bits. -/
def Fits (X : Type) (k : ℕ) := ∃ _ : Fintype X, Fintype.card X ≤ 2^k

namespace Fits
variable {X Y : Type} {a b : ℕ}

theorem mono (h : Fits X a) (g : a ≤ b) : Fits X b := by
  obtain ⟨f,k⟩ := h
  exact ⟨f,k.trans (Nat.pow_le_pow_right (by decide) g)⟩

theorem bound [i : Fintype X] (h : Fits X a) : Fintype.card X ≤ 2^a := by
  obtain ⟨f,k⟩ := h
  cases Subsingleton.elim f i
  exact k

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

end Fits
end Woca.Space
