module
public import Woca.Profile
public import Woca.Witness

@[expose] public section

namespace Woca.Gap
open PowerSeries Finset
noncomputable section

def limit (h k : ℕ) := if k = 0 then 2^(h-1) else
  k + 2^(h-1)*(h*(k+1).choose 2 - (2*k-1))

/-- Twice the bound, so no rounding of the half in the statement. -/
theorem limit_le (h k : ℕ) (pos : 1 ≤ h) :
    2*limit h k ≤ 2^(h-1)*max 2 h*(k+1)^2 := by
  let e := 2^(h-1)
  have ep : 0 < e := Nat.two_pow_pos _
  unfold limit
  split
  · rename_i eq
    subst k
    simp only [zero_add,one_pow,mul_one]
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · let m := (k+1).choose 2
    have em : 2*m = (k+1)*k := by
      unfold m
      rw [Nat.choose_two_right,Nat.add_sub_cancel]
      have h2 : 2 ∣ (k+1)*k := by
        rcases (show 2 ∣ k+1 ∨ 2 ∣ k by omega) with a|a
        · exact dvd_mul_of_dvd_left a _
        · exact dvd_mul_of_dvd_right a _
      exact Nat.mul_div_cancel' h2
    have hm : 2*k-1 ≤ h*m := by
      have le : m ≤ h*m := Nat.le_mul_of_pos_left _ pos
      have sq : (k:ℤ)^2 - 3*(k:ℤ) + 2 ≥ 0 := by
        by_cases hk : k = 1
        · subst k; decide
        nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) (show 0 ≤ (k:ℤ)-2 by omega)]
      have ge : 4*k ≤ (k+1)*k+2 := by
        zify
        nlinarith
      omega
    have save : k ≤ e*(2*k-1) := le_trans (by omega) (Nat.le_mul_of_pos_left _ ep)
    calc
      _ ≤ 2*(e*(2*k-1) + e*(h*m-(2*k-1))) := Nat.mul_le_mul_left _ (Nat.add_le_add_right save _)
      _ = e*h*(2*m) := by rw [← Nat.mul_add,Nat.add_sub_of_le hm]; ring
      _ ≤ e*max 2 h*(k+1)^2 := by
        rw [em,sq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (Nat.mul_le_mul_left _ (by omega))

theorem limit_main {h k K : ℕ} (hh : 2 ≤ h) (hk : k ≤ K) :
    limit h k ≤ h*2^(h-2)*(K+1)^2 := by
  have le := limit_le h k (by omega)
  rw [max_eq_right hh,show h-1 = h-2+1 by omega,pow_succ,
    show 2^(h-2)*2*h*(k+1)^2 = 2*(h*2^(h-2)*(k+1)^2) by ring] at le
  exact le_trans (by omega : limit h k ≤ h*2^(h-2)*(k+1)^2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

variable {A Q D F : Type*} [Field F] [Fintype D] [DecidableEq D] [Fintype A] [Fintype Q]
variable {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}
variable {k : ℕ} (T M : Fin (k+1) → A → Matrix D D F)

theorem independent_gap (sys : Proper b β Y) (l : Q → F) (μ : D → D → F)
    (nz : markedProfile T M Y l μ ≠ 0) :
    ∃ n ≤ limit (Fintype.card Q * Fintype.card D ^ 2) k, coeff n (markedProfile T M Y l μ) ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    let c := fun s : Coord Q D => l s.1 * μ s.2.1 s.2.2
    have eq : markedProfile T M Y l μ = tag 0 (profile (T 0) Y c) := by
      rw [marked_eq,show Fin.last 0 = 0 from rfl,block_diag T M sys]
      simp only [profile,map_sum,map_mul,tag_C,c,algebraMap_apply,MvPolynomial.algebraMap_eq]
    have ne : profile (T 0) Y c ≠ 0 := fun e => nz (by rw [eq,e,map_zero])
    obtain ⟨n,hn,non⟩ := gap_zero sys (T 0) c ne
    refine ⟨n,hn,?_⟩
    rw [eq,tag,RingHom.comp_apply,coeff_rescale,coeff_map]
    exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
      (MvPolynomial.C_ne_zero.mpr non)
  · rw [limit,ite_eq_right hk]
    exact positive_gap T M sys (Nat.pos_of_ne_zero hk) l μ nz

theorem independent_gap_vanish (sys : Proper b β Y) (l : Q → F) (μ : D → D → F)
    (van : ∀ n ≤ limit (Fintype.card Q * Fintype.card D ^ 2) k, coeff n (output Y l) = 0) :
    markedProfile T M Y l μ = 0 := by
  by_contra ne
  obtain ⟨n,hn,h⟩ := independent_gap T M sys l μ ne
  exact h (by rw [marked_coeff,van n hn]; simp)

theorem profile_detection (sys : Proper b β Y) (l : Q → F) (μ : D → D → F)
    (p b' n : ℕ) (size : Fintype.card Q = grammarSize p) (dim : Fintype.card D = block p b')
    (marks : k ≤ 4*budget p b') (van : ∀ j < n, coeff j (output Y l) = 0)
    (detect : coeff n (markedProfile T M Y l μ) ≠ 0) : n ≤ cutoff p b' := by
  have ne : markedProfile T M Y l μ ≠ 0 := fun h => detect (by rw [h,map_zero])
  obtain ⟨j,hj,h⟩ := independent_gap T M sys l μ ne
  rw [size,dim] at hj
  have hn : n ≤ j := by
    by_contra! lt
    exact h (by rw [marked_coeff,van j lt]; simp)
  have large : 2 ≤ branchSize p b' := by
    have a : 2 ≤ grammarSize p := by unfold grammarSize; have z : 0 < (p+1)^2 := pow_pos (Nat.succ_pos _) _; omega
    have bpos : 0 < block p b' := by unfold block; omega
    exact a.trans (Nat.le_mul_of_pos_right _ (pow_pos bpos _))
  exact hn.trans (hj.trans (limit_main large marks))

end
end Woca.Gap
