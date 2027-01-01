module
public import Woca.Nesting

@[expose] public section
namespace Woca.Machine

def allowance (m n r : ℕ) :=
  if n = 0 then 2^r else ((2*n-2)*(m+1)+(r+1))*2^m

theorem allowance_add {m i j n u v r : ℕ} (pos : 0 < r) (_cap : r ≤ m)
    (hu : u ≤ m) (hv : v ≤ m) (len : i+j ≤ n)
    (hi : i = n → u < r) (hj : j = n → v < r) :
    allowance m i u + allowance m j v ≤ allowance m n r := by
  by_cases hn : n = 0
  · have eu : u+1 ≤ r := hi (by omega)
    have ev : v+1 ≤ r := hj (by omega)
    have su := Nat.pow_le_pow_right (by decide : 0 < 2) eu
    have sv := Nat.pow_le_pow_right (by decide : 0 < 2) ev
    rw [pow_succ] at su sv
    simp only [allowance,hn,show i = 0 by omega,show j = 0 by omega,ite_true]
    omega
  have base (a b : ℕ) (hb : b ≤ m) :
      allowance m a b ≤ ((2*a-2)*(m+1)+(if a = 0 then 1 else b+1))*2^m := by
    by_cases h : a = 0
    · simpa [allowance,h] using Nat.pow_le_pow_right (by decide : 0 < 2) hb
    simp [allowance,h]
  apply (Nat.add_le_add (base i u hu) (base j v hv)).trans
  rw [allowance,ite_eq_right hn,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  by_cases ei : i = n
  · have := hi ei
    simp only [ei,show j = 0 by omega,ite_eq_right hn,ite_true,Nat.mul_zero,Nat.zero_sub,
      Nat.zero_mul,zero_add]; omega
  by_cases ej : j = n
  · have := hj ej
    simp only [ej,show i = 0 by omega,ite_eq_right hn,ite_true,Nat.mul_zero,Nat.zero_sub,
      Nat.zero_mul,zero_add]; omega
  by_cases en : n = 1
  · simp [en,show i = 0 by omega,show j = 0 by omega]
    omega
  have k : (2*i-2)+(2*j-2)+2 ≤ 2*n-2 := by omega
  have l := Nat.mul_le_mul_right (m+1) k
  rw [Nat.add_mul,Nat.add_mul] at l
  split_ifs <;> omega

theorem allowance_two {m n r : ℕ} (pos : 0 < r) (cap : r ≤ m) :
    2 ≤ allowance m n r :=
  allowance_add (i := 0) (j := 0) (u := 0) (v := 0) pos cap (by omega) (by omega)
    (by omega) (fun _ => pos) (fun _ => pos)

noncomputable section
variable {A Q E F : Type*} [Field F] [Fintype Q]
variable {B : Machine (Option A) Q E F} {x y : Head Q}
local notation "M" => grammarSize (Fintype.card Q)

theorem unary_length {e : E} {es} (h : B.Limited x)
    (d : B.Segment y es)
    (step : ∀ {fs}, B.Segment y fs → B.Segment x (e::fs))
    (ih : B.Limited y → es.length + 1 ≤ allowance M (B.spells es).length (B.level y)) :
    (e::es).length + 1 ≤ allowance M (B.spells (e::es)).length (B.level x) := by
  have g : B.Inside x y (B.letter e).toList [] :=
    fun fs s => ⟨e::fs,step s,by simp [spells_cons],by simp⟩
  obtain ⟨hy,le,lt⟩ := h.compare (step d) g (fs := es) (by simp [spells_cons])
  apply (Nat.add_le_add_right (ih hy) 1).trans
  exact allowance_add (j := 0) (v := 0) (B.level_pos _) (B.level_le _) (B.level_le _)
    (Nat.zero_le _) (by omega) lt (fun _ => B.level_pos _)

theorem Segment.length_le {es} (d : B.Segment x es) (h : B.Limited x) :
    es.length + 1 ≤ allowance M (B.spells es).length (B.level x) := by
  induction d with
  | stop => exact (by decide : 1 ≤ 2).trans (allowance_two (B.level_pos _) (B.level_le _))
  | drop => exact allowance_two (B.level_pos _) (B.level_le _)
  | flat ok m s ih => exact unary_length h s (.flat ok m ·) ih
  | rise ok m s ih => exact unary_length h s (.rise ok m ·) ih
  | @join s q e r t es fs ok m l k il ik =>
    have g : B.Inside (s,q,t) (true,B.dst e,some r) (B.letter e).toList (B.spells fs) :=
      fun us su => ⟨e::(us++fs),.join ok m su k,by simp [spells_cons,spells_add],by simp⟩
    have j : B.Inside (s,q,t) (s,r,t) ((B.letter e).toList ++ B.spells es) [] :=
      fun us su => ⟨e::(es++us),.join ok m l su,by simp [spells_cons,spells_add],by simp⟩
    obtain ⟨hl,_,lt⟩ := h.compare (.join ok m l k) g (fs := es) (by simp [spells_cons,spells_add])
    obtain ⟨hk,_,rt⟩ := h.compare (.join ok m l k) j (fs := fs) (by simp [spells_cons,spells_add])
    rw [List.length_cons,List.length_append,show es.length+fs.length+1+1 =
      es.length+1+(fs.length+1) by omega]
    apply (Nat.add_le_add (il hl) (ik hk)).trans
    exact allowance_add (B.level_pos _) (B.level_le _) (B.level_le _) (B.level_le _)
      (by simp [spells_cons,spells_add]) lt rt

theorem allowance_bound {m n r N : ℕ} (pos : 0 < m) (cap : r ≤ m) (len : n ≤ N) :
    allowance m n r ≤ 4*m*2^m*(N+1) := by
  rw [show 4*m*2^m*(N+1) = (4*m*(N+1))*2^m by ring]
  unfold allowance
  split
  · apply (Nat.pow_le_pow_right (by decide : 0 < 2) cap).trans
    exact Nat.le_mul_of_pos_left _ (by positivity)
  apply Nat.mul_le_mul_right
  nlinarith [Nat.mul_le_mul (show 2*n-2 ≤ 2*N by omega) (show m+1 ≤ 2*m by omega)]

/-- The bound is on individual successful paths, without collecting weights. -/
theorem success_length (h : B.FiniteSuccess) {w p} (mem : p ∈ B.successes w)
    {N m : ℕ} (len : w.length ≤ N) (size : Fintype.card Q ≤ m) :
    p.2.length ≤ 4*grammarSize m*2^(grammarSize m)*(N+1) := by
  obtain ⟨eq,nz⟩ := mem
  obtain ⟨start,rest⟩ := mul_ne_zero_iff.mp nz
  have d := (B.accepted_iff _ _).mp rest
  have bound := d.length_le (initial_limited h start)
  have pos : 0 < M := by unfold grammarSize; positivity
  have sm : M ≤ grammarSize m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right size 1) _)
  rw [eq] at bound
  apply (Nat.le_succ _).trans (bound.trans ((allowance_bound pos (B.level_le _) len).trans ?_))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 sm)
    (Nat.pow_le_pow_right (by decide) sm))

end
end Woca.Machine
