module
public import Woca.Update

@[expose] public section
namespace Woca.Machine
noncomputable section
open Matrix PowerSeries Finset
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [DecidableEq Q]
variable (B : Machine (Option A) Q E F)

def resolvent : Matrix Q Q (Bi F) := (Polynomial.X : Bi F) • (1 : Matrix Q Q (Bi F)) - B.transfer none

def symbolStep (a : A) := B.transfer (some a) * B.resolvent.adjugate

local notation "p" => Fintype.card Q
omit [Fintype Q] in
theorem resolvent_bound (s r : Q) : (B.resolvent s r).natDegree ≤ 2 := by
  simp only [resolvent,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  apply (Polynomial.natDegree_sub_le ..).trans
  exact max_le (by split <;> simp) (B.transfer_bound _ _ _)

theorem det_bound : B.resolvent.det.natDegree ≤ 2*p := by
  simpa [Nat.mul_comm] using det_radius B.resolvent (fun _ => 2) B.resolvent_bound

theorem det_nonzero : B.resolvent.det ≠ 0 := by
  let f : Bi F →+* Polynomial F := Polynomial.mapRingHom (Polynomial.evalRingHom (0 : F))
  have e : f.mapMatrix B.resolvent = (Polynomial.X : Polynomial F) • (1 : Matrix Q Q (Polynomial F)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,resolvent,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,transfer,Matrix.of_apply,map_sub,
      map_sum,map_mul,apply_ite f,map_zero,map_one]
    have h : f (Polynomial.C Polynomial.X) = 0 := by
      simp [f]
    simp only [h,zero_mul,ite_self,sum_const_zero,sub_zero]
    split <;> simp [f]
  intro hz
  have he := congrArg f hz
  rw [RingHom.map_det,e,det_smul,det_one,mul_one,map_zero] at he
  exact pow_ne_zero _ Polynomial.X_ne_zero he

theorem symbol_bound (a : A) (s r : Q) : (B.symbolStep a s r).natDegree ≤ 2*p := by
  rw [symbolStep,Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _
  apply Polynomial.natDegree_mul_le.trans
  have := adj_radius _ B.resolvent_bound u r
  have := B.transfer_bound (some a) s u
  omega

theorem emb_scale (z : Bi F) (T : Matrix Q Q (Bi F)) :
    embMat (z • T) = expandZ z • embMat T := by
  ext i j
  simp only [embMat,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem step_error (x : List A) (a : A) (s : Q) :
    Low 2 ((B.front (x++[a]) ᵥ* embMat B.resolvent -
      B.front x ᵥ* embMat (B.transfer (some a))) s) := by
  have h := (B.update_high none (x++[a]) s).plus (B.update_high (some a) x s)
  rw [resolvent,map_sub,emb_scale,map_one,expandZ_X,vecMul_sub,vecMul_smul,
    vecMul_one,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,B.last_sum x a s]
  convert h using 1
  ring

theorem cleared_step (x : List A) (a : A) (s : Q) :
    Low (2*p) (expandZ B.resolvent.det * B.front (x++[a]) s -
      (B.front x ᵥ* embMat (B.symbolStep a)) s) := by
  let u := B.front (x++[a]) ᵥ* embMat B.resolvent - B.front x ᵥ* embMat (B.transfer (some a))
  have h : Low (2*p) ((u ᵥ* embMat B.resolvent.adjugate) s) := by
    apply Low.total
    intro i _
    have hi := adj_radius _ B.resolvent_bound i s
    rw [Nat.add_comm] at hi
    exact ((B.step_error x a i).prod (Low.of_degree le_rfl)).mono hi
  unfold u at h
  rw [sub_vecMul,vecMul_vecMul,vecMul_vecMul,← map_mul,← map_mul,
    Matrix.mul_adjugate,emb_scale,map_one,vecMul_smul,vecMul_one] at h
  exact h

theorem padded (L : ℕ) (v : List A) (hv : v.length ≤ L) :
    ∃ T : Matrix Q Q (Bi F), (∀ s r, (T s r).natDegree ≤ 2*p*L) ∧
      ∀ x s, Low (2*p*L) (expandZ (B.resolvent.det^L) * B.front (x++v) s -
        (B.front x ᵥ* embMat T) s) := by
  induction v using List.reverseRecOn generalizing L with
  | nil =>
    refine ⟨B.resolvent.det^L • 1,?_,?_⟩
    · intro s r
      simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
      split
      · rw [mul_one]
        apply Polynomial.natDegree_pow_le.trans
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left L B.det_bound
      simp
    intro x s j _
    rw [emb_scale,map_one,vecMul_smul,vecMul_one,List.append_nil,
      Pi.smul_apply,smul_eq_mul,sub_self,map_zero]
  | append_singleton v a ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by simp at hv; omega)
    obtain ⟨T,d,e⟩ := ih l (by simpa using hv)
    refine ⟨T * B.symbolStep a,?_,?_⟩
    · intro s r
      rw [Matrix.mul_apply,Nat.mul_succ]
      apply Polynomial.natDegree_sum_le_of_forall_le
      exact fun i _ => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (d s i) (B.symbol_bound a i r))
    intro x s
    have pd : (B.resolvent.det^l).natDegree ≤ 2*p*l := by
      apply Polynomial.natDegree_pow_le.trans
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left l B.det_bound
    let D := expandZ (B.resolvent.det^l)
    have err : Low (2*p*l+2*p) (((D • B.front (x++v) - B.front x ᵥ* embMat T) ᵥ*
        embMat (B.symbolStep a)) s) := by
      apply Low.total
      exact fun i _ => (e x i).prod (Low.of_degree (B.symbol_bound a i s))
    have res := err.plus ((Low.of_degree pd).prod (B.cleared_step (x++v) a s))
    rw [sub_vecMul,smul_vecMul,vecMul_vecMul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at res
    rw [Nat.mul_succ,← List.append_assoc,map_mul,pow_succ,map_mul]
    unfold D at res
    convert res using 1
    ring

end
end Woca.Machine
