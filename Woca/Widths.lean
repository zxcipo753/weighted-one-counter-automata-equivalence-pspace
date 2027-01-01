module
public import Woca.Search

@[expose] public section
namespace Woca.Space
open Machine Succinct

/-- These bounds use only addition, multiplication and fixed powers. -/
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

theorem total_width {A : Type} (h : p ≤ s) (x : Candidate A p) :
    size (unpack x) ≤ 2^(slots s + (slots s + (wordBits s+2))) := by
  have k : slots p ≤ 2^slots s := (slots_mono h).trans Nat.lt_two_pow_self.le
  rw [pow_add,pow_add]
  exact (total_bound _).trans (Nat.mul_le_mul ((unpack_le _).trans k)
    (Nat.mul_le_mul k ((Nat.le_succ _).trans (extent h))))

theorem residue_width {d : ℕ} (h : p ≤ s) (lo : 2 ≤ d) (hi : d ≤ last s (horizon p)) :
    Fits (ZMod d) (modBits s) := by
  let : NeZero d := ⟨by omega⟩
  exact ⟨inferInstance,by rw [ZMod.card]; exact hi.trans (mod_width h)⟩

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

end Woca.Space
