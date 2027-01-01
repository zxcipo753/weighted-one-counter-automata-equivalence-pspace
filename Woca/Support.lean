module
public import Woca.Descent

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F R I : Type*} [Field F] [Ring R]

def Hit (H : Tower R) (n l : ℕ) := coeff l (coeff n H) ≠ 0

namespace Hit
variable {n l : ℕ} {H K : Tower R}

theorem add (h : Hit (H+K) n l) : Hit H n l ∨ Hit K n l := by
  by_contra! h'
  simp [Hit] at h'
  exact h (by simp [h'])

theorem total {s : Finset I} {f : I → Tower R} (h : Hit (∑ i ∈ s, f i) n l) :
    ∃ i ∈ s, Hit (f i) n l := by
  by_contra! z
  apply h
  rw [map_sum,map_sum]
  exact sum_eq_zero fun i hi => not_not.mp (z i hi)

theorem mul (h : Hit (H*K) n l) :
    ∃ a b i j, Hit H a i ∧ Hit K b j ∧ a+b = n ∧ i+j = l := by
  unfold Hit at h
  rw [coeff_mul,map_sum] at h
  obtain ⟨⟨a,b⟩,ab,u⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at u
  obtain ⟨⟨i,j⟩,ij,v⟩ := exists_ne_zero_of_sum_ne_zero u
  exact ⟨a,b,i,j,left_ne_zero_of_mul v,right_ne_zero_of_mul v,
    mem_antidiagonal.mp ab,mem_antidiagonal.mp ij⟩

theorem one (h : Hit (1 : Tower R) n l) : n = 0 ∧ l = 0 := by
  cases n <;> cases l <;> simp_all [Hit,coeff_one]

theorem never (h : Hit (0 : Tower R) n l) : False := h (by simp)

end Hit

variable [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F}

omit [Fintype E] [Fintype Q] in
theorem factor_hit {n l : ℕ} {e : E} (h : Hit (B.factor e) n l) :
    n = 1 ∧ l = (B.letter e).toList.length := by
  unfold Hit factor at h
  rw [coeff_mul_C,coeff_X] at h
  split at h
  · rename_i hn
    rw [one_mul] at h
    refine ⟨hn,?_⟩
    unfold token at h
    cases he : B.letter e with
    | none =>
      rw [he] at h
      cases l <;> simp_all [coeff_one]
    | some a =>
      simp only [he,terminal,coeff_C_mul,coeff_X] at h
      split at h
      · assumption
      simp at h
  simp at h

theorem Solves.support (eq : B.Solves Y) {n l : ℕ} {x : Head Q} (hit : Hit (Y x) n l) :
    ∃ es, B.Segment x es ∧ es.length = n ∧ (B.spells es).length = l := by
  induction n using Nat.strong_induction_on generalizing l x with
  | h n ih =>
    rcases x with ⟨s,q,t⟩
    rw [eq,stepMap] at hit
    rcases hit.add with h|h
    · unfold Hit at h
      simp only [coeff_C] at h
      split at h
      · rename_i hn
        subst n
        cases t with
        | some => simp [base] at h
        | none =>
          have fin : B.final q s ≠ 0 := by intro z; simp [base,z] at h
          cases l with
          | zero => exact ⟨[],.stop fin,rfl,rfl⟩
          | succ => simp [coeff_one] at h
      simp at h
    obtain ⟨e,he,g⟩ := h.total
    have ok : B.legal s q e := (mem_filter.mp he).2
    obtain ⟨a,b,i,j,u,v,rfl,rfl⟩ := g.mul
    obtain ⟨rfl,rfl⟩ := factor_hit u
    dsimp only [afterEdge] at v
    cases m : B.move e with
    | down =>
      rw [m] at v
      simp only at v
      split at v
      · rename_i ht
        subst t
        obtain ⟨rfl,rfl⟩ := v.one
        exact ⟨[e],.drop ok m,rfl,by rw [spells_cons]; simp [spells]⟩
      exact v.never.elim
    | stay =>
      rw [m] at v
      obtain ⟨us,d,rfl,rfl⟩ := ih b (by omega) v
      exact ⟨e::us,.flat ok m d,by simp; omega,by simp [spells_cons]⟩
    | up =>
      rw [m] at v
      rcases v.add with top | loop
      · split at top
        · rename_i ht
          subst t
          obtain ⟨us,d,rfl,rfl⟩ := ih b (by omega) top
          exact ⟨e::us,.rise ok m d,by simp; omega,by simp [spells_cons]⟩
        exact top.never.elim
      obtain ⟨r,_,k⟩ := loop.total
      obtain ⟨c,d,i,j,hc,hd,rfl,rfl⟩ := k.mul
      obtain ⟨us,leftSeg,rfl,rfl⟩ := ih c (by omega) hc
      obtain ⟨vs,f,rfl,rfl⟩ := ih d (by omega) hd
      exact ⟨e::(us++vs),.join ok m leftSeg f,by simp; omega,by simp [spells_cons,spells_add]⟩

def Productive (B : Machine (Option A) Q E F) (x : Head Q) := ∃ es, B.Segment x es

theorem Solves.destroy (eq : B.Solves Y) {x : Head Q} (h : ¬ B.Productive x) : Y x = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  apply PowerSeries.ext
  intro l
  rw [map_zero]
  by_contra a
  obtain ⟨es,d,_⟩ := eq.support (x := x) (n := n) (l := l) a
  exact h ⟨es,d⟩

theorem Solves.project (eq : B.Solves Y) {x : Head Q} (h : B.Limited x) :
    ∃ g, Collect (Y x) g := by
  apply Collect.exists_of_finite
  intro l
  refine ⟨allowance (grammarSize (Fintype.card Q)) l (B.level x),fun n le => ?_⟩
  by_contra a
  obtain ⟨es,d,len,w⟩ := eq.support (x := x) (n := n) (l := l) a
  have e := d.length_le h
  rw [len,w] at e
  omega

end
end Woca.Machine
