module
public import Woca.Widths

@[expose] public section
namespace Woca.Space
open Machine Succinct Process

variable {A Q E : Type} [DecidableEq A] [DecidableEq Q] [Fintype Q] [Fintype E] [Fintype A]
    (B : Machine (Option A) Q E ℚ) (T : Tables A Q E)
    {p n d : ℕ}

theorem oneTest_space (hp : p ≤ input B) (hn : n ≤ cutoff p p)
    (lo : 2 ≤ d) (hi : d ≤ last (input B) (horizon p)) (f : ℕ → Option A) :
    Fits (oneTest B T n (horizon p) f d).State (entryBits (input B)) := by
  let s := input B
  have index : Fits Q s := ⟨inferInstance,(state_size B).trans Nat.lt_two_pow_self.le⟩
  have slot : Fits (Slot Q E) s := ⟨inferInstance,(table_size B).trans Nat.lt_two_pow_self.le⟩
  have scalar := residue_width hp lo hi
  have l (i j : Vertex Q n (horizon p)) :
      Fits (leaf B T n (horizon p) f d i j).State (s+modBits s+2) := by
    unfold leaf total
    exact scan_space (c := 0) slot scalar fun _ => Fits.unit
  have lemmaPower := power_space (T.states.vertices n (horizon p))
    (leaf B T n (horizon p) f d) (vertices_fit hp hn index) scalar l
    (digits (horizon p+2)) (horizon p+2) none (some none)
  exact lemmaPower.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (depth hp)) _)

theorem testCode_space (hp : p ≤ input B) (x : Candidate A p) :
    Fits (testCode B T x).State (modBits (input B)+1+entryBits (input B)+2) := by
  unfold testCode
  dsimp only
  split
  · rename_i l
    have index : Fits (Fin (last (input B) (horizon p)-1)) (modBits (input B)) :=
      Fits.fin ((Nat.sub_le _ _).trans (mod_width hp))
    unfold every
    apply scan_space index Fits.bool
    intro j
    apply oneTest_space B T hp l (by omega)
    omega
  exact Fits.unit.mono (Nat.zero_le _)

theorem search_space (hp : p ≤ input B) :
    Fits (search B T p).State (registerBits (input B)) := by
  have alphabet : Fits A (input B) := ⟨inferInstance,(letter_size B).trans Nat.lt_two_pow_self.le⟩
  exact scan_space (code_fit hp alphabet) Fits.bool (testCode_space B T hp)

end Woca.Space
