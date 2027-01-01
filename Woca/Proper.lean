module
public import Woca.Detection

@[expose] public section
namespace Woca.Gap
open PowerSeries Finset
noncomputable section
variable {A Q F : Type*} [Field F] [Fintype A] [Fintype Q]

abbrev WS (A F : Type*) [Field F] := PowerSeries (Words A F)

def terminal (f : A → F) : WS A F :=
  C (∑ a, MonoidAlgebra.single (FreeMonoid.of a) (f a))*X

def truncStep (b : A → Q → F) (β : Q → Q → Q → F) (Y : Q → WS A F) (q : Q) :=
  C (letters b q)*X + ∑ i, ∑ j, β q i j • (Y i * Y j)

theorem stable {b : A → Q → F} {β : Q → Q → Q → F} {Y Z : Q → WS A F}
    (hy : ∀ i, constantCoeff (Y i) = 0) (hz : ∀ i, constantCoeff (Z i) = 0)
    {n : ℕ} (same : ∀ m < n, ∀ i, coeff m (Y i) = coeff m (Z i)) (q : Q) :
    coeff n (truncStep b β Y q) = coeff n (truncStep b β Z q) := by
  simp only [truncStep,map_add,map_sum,coeff_smul,coeff_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  rintro ⟨r,s⟩ h
  have e : r+s = n := mem_antidiagonal.mp h
  dsimp only
  by_cases hr : r = 0
  · simp [hr,coeff_zero_eq_constantCoeff,hy,hz]
  by_cases hs : s = 0
  · simp [hs,coeff_zero_eq_constantCoeff,hy,hz]
  rw [same _ (by omega),same s (by omega)]

theorem proper_exists (b : A → Q → F) (β : Q → Q → Q → F) : ∃ Y, Proper b β Y := by
  let Z := fun n => (truncStep b β)^[n] (0 : Q → WS A F)
  have step (n : ℕ) : Z (n+1) = truncStep b β (Z n) := Function.iterate_succ_apply' _ _ _
  have zero (n : ℕ) (i : Q) : constantCoeff (Z n i) = 0 := by
    induction n generalizing i with
    | zero => simp [Z]
    | succ n ih => rw [step]; simp [truncStep,ih]
  have eq (n m : ℕ) (h : n ≤ m) (q : Q) : coeff n (Z n q) = coeff n (Z m q) := by
    induction n using Nat.strong_induction_on generalizing m q with
    | h n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff,zero]
      | succ n =>
        obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        rw [step,step]
        apply stable (zero n) (zero r)
        intro j hj s
        exact (ih j hj n (by omega) s).symm.trans (ih j hj r (by omega) s)
  let Y := fun i => mk fun n => coeff n (Z n i)
  have yz (i) : constantCoeff (Y i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; simp [Y,Z]
  refine ⟨Y,yz,?_⟩
  intro q
  apply PowerSeries.ext
  intro n
  change coeff n (Y q) = coeff n (truncStep b β Y q)
  rw [show coeff n (Y q) = _ from coeff_mk n (fun j => coeff j (Z j q)),eq n (n+1) (by omega),step]
  apply stable (zero n) yz
  intro j hj i
  simpa [Y] using (eq j n hj.le i).symm

/-- Scalar-valued formal rule templates: terminal sums and binary products. -/
def Form (g : (Q → WS A F) → WS A F) :=
  ∃ f : A → F, ∃ h : Q → Q → F, ∀ Y, g Y = terminal f + ∑ i, ∑ j, h i j • (Y i*Y j)

namespace Form
variable {g r : (Q → WS A F) → WS A F}

theorem atom (f : A → F) : Form (fun _ : Q → WS A F => terminal f) :=
  ⟨f,fun _ _ => 0,fun _ => by simp⟩

theorem zero : Form (fun _ : Q → WS A F => 0) :=
  ⟨fun _ => 0, fun _ _ => 0,fun _ => by simp [terminal]⟩

theorem prod (i j : Q) : Form (fun Y : Q → WS A F => Y i * Y j) := by
  classical
  refine ⟨fun _ => 0,fun u v => if u = i ∧ v = j then 1 else 0,?_⟩
  intro Y
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [terminal,ite_smul]
  intro u _ hu; simp [hu]

theorem add (hg : Form g) (hr : Form r) : Form (fun Y => g Y+r Y) := by
  obtain ⟨f,b,h⟩ := hg
  obtain ⟨f',b',h'⟩ := hr
  refine ⟨f+f',b+b',fun Y => ?_⟩
  simp only [h,h',Pi.add_apply,add_smul,sum_add_distrib,terminal,
    MonoidAlgebra.single_add,map_add,add_mul]
  exact add_add_add_comm _ _ _ _

theorem scale (c : F) (hg : Form g) : Form (fun Y => c • g Y) := by
  obtain ⟨f,b,h⟩ := hg
  refine ⟨c • f,c • b,fun Y => ?_⟩
  simp only [h,Pi.smul_apply,smul_add,smul_sum,smul_smul,smul_eq_mul,terminal]
  congr 1
  rw [← smul_mul_assoc]
  congr 1
  apply PowerSeries.ext
  intro n
  simp [coeff_C,smul_sum,MonoidAlgebra.smul_single]

theorem sum {ι : Type*} (s : Finset ι) (f : (Q → WS A F) → ι → WS A F)
    (h : ∀ i, Form (fun Y => f Y i)) : Form (fun Y => ∑ i ∈ s, f Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (Q := Q) (A := A) (F := F))
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

end Form

theorem realize (g : (Q → WS A F) → Q → WS A F) (hg : ∀ q, Form (fun Y => g Y q)) :
    ∃ b β Y, Proper b β Y ∧ ∀ q, Y q = g Y q := by
  choose f h e using hg
  obtain ⟨Y,sys⟩ := proper_exists (fun a q => f q a) h
  exact ⟨_,_,Y,sys,fun q => (sys.eq q).trans (e q Y).symm⟩

end
end Woca.Gap
