module
public import Woca.Projection

@[expose] public section
namespace Woca.Gap
noncomputable section
open PowerSeries Finset
open scoped Classical
variable {A F V I : Type*} [Field F] [Fintype A] [Fintype V]

/-- Equality at the given tuple to a scalar constant plus a proper
right-hand side. No linear variable terms are allowed. -/
def Fit (Z : V → WS A F) (g : WS A F) :=
  ∃ c : F, ∃ f, Form f ∧ g = c • (1 : WS A F) + f Z

namespace Fit
variable {Z : V → WS A F} {g h : WS A F}

theorem scalar (Z : V → WS A F) (c : F) : Fit Z (c • (1 : WS A F)) :=
  ⟨c,_,Form.zero,by simp⟩
theorem zero (Z : V → WS A F) : Fit Z 0 := by simpa using scalar Z 0
theorem atom (Z : V → WS A F) (a : A → F) : Fit Z (terminal a) :=
  ⟨0,_,Form.atom a,by simp⟩
theorem prod (Z : V → WS A F) (i j : V) : Fit Z (Z i * Z j) :=
  ⟨0,_,Form.prod i j,by simp⟩

theorem add (hg : Fit Z g) (hh : Fit Z h) : Fit Z (g+h) := by
  obtain ⟨c,f,hf,rfl⟩ := hg
  obtain ⟨d,k,hk,rfl⟩ := hh
  exact ⟨c+d,_,hf.add hk,by rw [add_smul,add_add_add_comm]⟩

theorem scale (a : F) (hg : Fit Z g) : Fit Z (a • g) := by
  obtain ⟨c,f,hf,rfl⟩ := hg
  exact ⟨a*c,_,hf.scale a,by simp [smul_add,smul_smul]⟩

theorem scale_if (a : F) (hg : a ≠ 0 → Fit Z g) : Fit Z (a • g) := by
  by_cases z : a = 0
  · rw [z,zero_smul]; exact zero Z
  exact scale a (hg z)

theorem sub (hg : Fit Z g) (hh : Fit Z h) : Fit Z (g-h) := by
  simpa [sub_eq_add_neg] using hg.add (hh.scale (-1))

theorem total (s : Finset I) (f : I → WS A F) (h : ∀ i ∈ s, Fit Z (f i)) :
    Fit Z (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero Z
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ g => h _ (mem_insert_of_mem g))

theorem binary (a b : F) (i j : V) (pi : Fit Z (Z i)) (pj : a ≠ 0 → Fit Z (Z j)) :
    Fit Z ((a • (1 : WS A F) + Z i) * (b • (1 : WS A F) + Z j)) := by
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,
    mul_smul_comm,mul_one,smul_smul]
  exact ((scalar Z _).add (scale_if a pj)).add ((scale b pi).add (prod Z _ _))

/-- The last cubic term is supplied separately by the matched-push table. -/
theorem cubic (a b c : F) (i j k : V) (pi : Fit Z (Z i))
    (pj : a ≠ 0 → c ≠ 0 → Fit Z (Z j)) (pk : a ≠ 0 → b ≠ 0 → Fit Z (Z k)) :
    Fit Z ((a • (1 : WS A F) + Z i) *
      ((b • (1 : WS A F) + Z j) * (c • (1 : WS A F) + Z k)) - Z i*Z j*Z k) := by
  rw [add_mul,add_sub_assoc,smul_mul_assoc,one_mul]
  apply Fit.add
  · apply scale_if
    intro ha
    rw [add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,
      mul_smul_comm,mul_one,smul_smul]
    exact ((scalar Z _).add (scale_if b (pk ha))).add
      ((scale_if c (pj ha)).add (prod Z _ _))
  rw [← mul_assoc, mul_add (Z i), add_mul, mul_add (Z i * Z j),add_sub_assoc,
    add_sub_cancel_right,mul_smul_comm,mul_one,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,mul_one]
  exact (((pi.scale b).scale c).add ((prod Z i k).scale b)).add ((prod Z i j).scale c)

theorem proper (zero : ∀ i, constantCoeff (Z i) = 0) (fit : ∀ i, Fit Z (Z i)) :
    ∃ b β, Proper b β Z := by
  have rows (i : V) : ∃ a : A → F, ∃ h : V → V → F,
      Z i = terminal a + ∑ j, ∑ k, h j k • (Z j * Z k) := by
    obtain ⟨c,f,⟨a,h,e⟩,r⟩ := fit i
    rw [e] at r
    have hc := congrArg constantCoeff r
    simp only [zero,terminal,map_add,map_sum,map_mul,constantCoeff_X,mul_zero,
      constantCoeff_smul,smul_zero,sum_const_zero,add_zero,map_one] at hc
    have cz : c = 0 := by
      simpa using congrArg (fun f : Words A F => f.coeff 1) hc.symm
    exact ⟨a,h,by simpa [cz] using r⟩
  choose a h he using rows
  exact ⟨fun u i => a i u,h,zero,he⟩

end Fit
end
end Woca.Gap
