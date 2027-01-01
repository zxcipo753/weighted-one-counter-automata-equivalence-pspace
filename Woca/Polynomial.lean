module
public import Woca.Decision

@[expose] public section
namespace Woca.Space
open Polynomial Machine Finset Succinct

/-- Equality with a polynomial over the naturals, including monotonicity. -/
def Poly (f : ℕ → ℕ) :=
  (∃ P : Polynomial ℕ, ∀ s, f s = P.eval s) ∧ Monotone f

namespace Poly
variable {f g : ℕ → ℕ}

theorem id : Poly (fun s => s) := ⟨⟨X,by simp⟩,monotone_id⟩
theorem const (a : ℕ) : Poly (fun _ => a) := ⟨⟨C a,by simp⟩,monotone_const⟩
theorem add (h : Poly f) (k : Poly g) : Poly (fun s => f s + g s) := by
  obtain ⟨P,hp⟩ := h.1
  obtain ⟨Q,hq⟩ := k.1
  exact ⟨⟨P+Q,by simp [hp,hq]⟩,fun _ _ e => Nat.add_le_add (h.2 e) (k.2 e)⟩

theorem mul (h : Poly f) (k : Poly g) : Poly (fun s => f s * g s) := by
  obtain ⟨P,hp⟩ := h.1
  obtain ⟨Q,hq⟩ := k.1
  exact ⟨⟨P*Q,by simp [hp,hq]⟩,fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem square (h : Poly f) : Poly (fun s => (f s)^2) := by simpa only [sq] using h.mul h

theorem scale : Poly scaleBits :=
  (((id.mul id).add id).add id).add (const 1)

theorem grammar : Poly grammarSize :=
  (const 11).mul (id.add (const 1)).square

theorem period : Poly (fun s => block s s) :=
  (((const 4).mul id).mul id.square).add (const 2)

theorem shape : Poly (fun s => branchSize s s) := grammar.mul period.square

theorem count : Poly slots := by
  have h : Poly (fun s => height s s) :=
    id.mul ((((const 2).mul id).mul period).add (const 1))
  exact ((const 4).mul ((h.add (const 1)).mul period)).add (const 1)

theorem word : Poly wordBits := (shape.add shape).add (count.mul (const 2))
theorem time : Poly timeBits :=
  ((((const 2).add grammar).add grammar).add (word.add (const 1))).add (const 2)
theorem modulus : Poly modBits := (const 1).add (scale.add time)
theorem vertex : Poly vertexBits := ((word.add (const 2)).add (id.add time)).add (const 2)
theorem code : Poly codeBits :=
  ((((id.add (const 1)).mul count).add (word.add (const 2))).add (const 1)).mul count
theorem entry : Poly entryBits :=
  ((id.add modulus).add (const 2)).add
    (time.mul ((vertex.add ((const 2).mul modulus)).add (const 3)))
theorem registers : Poly registerBits :=
  ((code.add (const 1)).add (((modulus.add (const 1)).add entry).add (const 2))).add (const 2)

end Poly

variable {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E] [Fintype S] [Fintype D]
    (B : Machine (Option A) Q E ℚ) (C : Machine (Option A) S D ℚ)

omit [Fintype A] in
theorem width_sum : width (B.difference C) ≤ width B + width C := by
  have a (i : Slot Q E) : precision (B.original i) ≤ width B + width C :=
    (le_sup (f := fun j => precision (B.original j)) (mem_univ i)).trans (Nat.le_add_right ..)
  have b (i : Slot S D) : precision (C.original i) ≤ width B + width C :=
    (le_sup (f := fun j => precision (C.original j)) (mem_univ i)).trans (Nat.le_add_left ..)
  apply Finset.sup_le
  rintro (u|((q|r)|((⟨q|r,t⟩)|(e|d)))) _
  · exact a (.inl u)
  · exact a (.inr (.inl q))
  · simpa [original,difference,precision] using b (.inr (.inl r))
  · exact a (.inr (.inr (.inl (q,t))))
  · exact b (.inr (.inr (.inl (r,t))))
  · exact a (.inr (.inr (.inr e)))
  exact b (.inr (.inr (.inr d)))

theorem input_sum : input (B.difference C) ≤ input B + input C := by
  have := width_sum B C
  simp only [input,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

def binarySize :=
  Fintype.card A + Fintype.card Q + Fintype.card (Slot Q E) +
    (∑ i, (digits (B.original i).den + digits (B.original i).num.natAbs)) + 1

theorem input_le : input B ≤ binarySize B := by
  unfold input binarySize
  gcongr
  apply Finset.sup_le
  intro i hi
  exact (max_le (Nat.le_add_left ..) (Nat.le_add_right ..)).trans
    (single_le_sum (f := fun j => digits (B.original j).den + digits (B.original j).num.natAbs)
      (fun j _ => Nat.zero_le _) hi)

theorem polynomial_space :
    ∃ P : Polynomial ℕ, ∀ {A Q E S D : Type} [Fintype A] [Fintype Q] [Fintype E]
      [Fintype S] [Fintype D] (B : Machine (Option A) Q E ℚ) (C : Machine (Option A) S D ℚ),
      registerBits (input (B.difference C)) ≤ P.eval (binarySize B + binarySize C) := by
  obtain ⟨P,h⟩ := Poly.registers.1
  refine ⟨P,?_⟩
  intro A Q E S D _ _ _ _ _ B C
  rw [← h]
  exact Poly.registers.2 ((input_sum B C).trans (Nat.add_le_add (input_le B) (input_le C)))

end Woca.Space
