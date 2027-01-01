module
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Woca
open List Finset
variable {A : Type*}

/-- Concatenation power, with the empty word as unit. -/
def copies (u : List A) : ℕ → List A
  | 0 => []
  | e+1 => u ++ copies u e

/-- Exact period and literal costs in (2), including the trailing literal. -/
inductive Description (L : ℕ) : List A → ℕ → ℕ → Prop
  | stop (v : List A) : Description L v 0 v.length
  | more (v u : List A) (e : ℕ) {w : List A} {p c : ℕ}
      (short : 0 < u.length ∧ u.length ≤ L) (pos : 0 < e)
      (tail : Description L w p c) :
      Description L (v ++ copies u e ++ w) (u.length + p) (v.length + c)

variable {w : List A} {L p c : ℕ}

theorem Description.prepend (d : Description L w p c) (a : List A) :
    Description L (a ++ w) p (a.length + c) := by
  cases d with
  | stop => simpa using Description.stop (L := L) (a ++ w)
  | more v u e h he t => simpa [Nat.add_assoc] using Description.more (a ++ v) u e h he t

theorem Description.join {z : List A} {r b : ℕ} (d : Description L w p c)
    (t : Description L z r b) : Description L (w ++ z) (p+r) (c+b) := by
  induction d with
  | stop v => simpa using t.prepend v
  | more v u e h he _ ih => simpa [Nat.add_assoc] using Description.more v u e h he ih

theorem power_split (w : List A) (p : ℕ) (hp : 0 < p)
    (per : HasPeriod w p) :
    ∃ e r, w = copies (w.take p) e ++ r ∧ r.length < p ∧ (p ≤ w.length → 0 < e) := by
  by_cases hw : w.length < p
  · exact ⟨0,w,rfl,hw,by omega⟩
  have per' : HasPeriod (w.drop p) p := by
    apply hasPeriod_iff_getElem?.mpr
    intro i hi
    rw [length_drop] at hi
    rw [getElem?_drop, getElem?_drop, ← Nat.add_assoc]
    exact hasPeriod_iff_getElem?.mp per _ (by omega)
  obtain ⟨e,r,hr,hp',_⟩ := power_split (w.drop p) p hp per'
  have orig := take_append_drop p w
  by_cases hs : (w.drop p).length < p
  · exact ⟨1,w.drop p,by simp [copies],hs,by omega⟩
  have same : (w.drop p).take p = w.take p := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p
    · rw [getElem?_take_of_lt hi, getElem?_take_of_lt hi, getElem?_drop, Nat.add_comm]
      rw [length_drop] at hs
      exact (hasPeriod_iff_getElem?.mp per i (by omega)).symm
    · rw [getElem?_eq_none (by simp; omega), getElem?_eq_none (by simp; omega)]
  rw [same] at hr
  exact ⟨e+1,r,by rw [copies, append_assoc, ← hr, orig], hp', by omega⟩
termination_by w.length
decreasing_by simp; omega

def window (w : List A) (t i : ℕ) := (w.drop i).take t

def Good (w : List A) (t : ℕ) (S : Finset (List A)) :=
  ∀ i, i+t ≤ w.length → window w t i ∈ S

/-- A repeated window forces equality up to the right boundary when
deleting the last letter is injective on the dictionary. -/
theorem extend_match {n i j : ℕ} {S : Finset (List A)}
    (good : Good w (n+1) S) (det : Set.InjOn (take n) (↑S : Set (List A)))
    (lt : i < j) (eq : window w (n+1) i = window w (n+1) j) :
    HasPeriod (w.drop i) (j-i) := by
  have long : ∀ m, j+m ≤ w.length → window w m i = window w m j := by
    intro m
    induction m with
    | zero => simp [window]
    | succ m ih =>
      intro hm
      by_cases small : m ≤ n
      · simpa [window, take_take, min_eq_left (show m+1 ≤ n+1 by omega)] using
          congrArg (take (m+1)) eq
      have prev := ih (by omega)
      have last : window w (n+1) (i+(m-n)) = window w (n+1) (j+(m-n)) := by
        apply det (good _ (by omega)) (good _ (by omega))
        simpa [window, take_take, drop_take, drop_drop, show m-(m-n) = n by omega] using
          congrArg (drop (m-n)) prev
      unfold window at *
      rw [show m+1 = (m-n)+(n+1) by omega, take_add, take_add (l := drop j w), drop_drop, drop_drop, last]
      have pre := congrArg (take (m-n)) prev
      simp only [take_take, min_eq_left (Nat.sub_le m n)] at pre
      rw [pre]
  apply hasPeriod_iff_getElem?.mpr
  intro m hm
  rw [length_drop] at hm
  have h := congrArg (fun s : List A => s[m]?) (long (m+1) (by omega))
  simp only [window, getElem?_take_of_lt (Nat.lt_succ_self _), getElem?_drop] at h
  rw [getElem?_drop, getElem?_drop, show i+(m+(j-i)) = j+m by omega]
  exact h

theorem good_piece (w : List A) (t : ℕ) (S : Finset (List A)) (bound : S.card ≤ t)
    (good : Good w t S) (ht : t ≤ L) :
    ∃ p c, Description L w p c ∧ p ≤ t ∧ c ≤ 2*t := by
  classical
  induction t generalizing w S with
  | zero =>
    have h := Finset.card_pos.mpr (show S.Nonempty from ⟨_,good 0 (by omega)⟩)
    omega
  | succ n ih =>
    by_cases small : w.length ≤ 2*(n+1)
    · exact ⟨_,_,.stop w,by omega,small⟩
    by_cases det : Set.InjOn (take n) (↑S : Set (List A))
    · have dup : ∃ i j, i < j ∧ j ≤ n+1 ∧ window w (n+1) i = window w (n+1) j := by
        obtain ⟨i,hi,j,hj,ne,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (s := range (n+2)) (t := S) (f := window w (n+1)) (by rw [card_range]; omega)
          (fun k hk => good k (by have := Finset.mem_range.mp hk; omega))
        rw [Finset.mem_range] at hi hj
        rcases lt_or_gt_of_ne ne with h|h
        · exact ⟨i,j,h,by omega,hij⟩
        · exact ⟨j,i,h,by omega,hij.symm⟩
      obtain ⟨i,j,h,hj,eq⟩ := dup
      obtain ⟨e,r,he,hr,pos⟩ := power_split _ _ (by omega) (extend_match good det h eq)
      have len : ((w.drop i).take (j-i)).length = j-i := by simp; omega
      have d := Description.more (L := L) (w.take i) ((w.drop i).take (j-i)) e
        (by omega) (pos (by rw [length_drop]; omega)) (.stop r)
      rw [append_assoc, ← he, take_append_drop] at d
      exact ⟨_,_,d,by omega,by rw [length_take]; omega⟩
    · have card : (S.image (take n)).card ≤ n := by
        have := Finset.card_image_le (s := S) (f := take n)
        have ne := mt Finset.card_image_iff.mp det
        omega
      have pre : Good (w.take (w.length-1)) n (S.image (take n)) := by
        intro i hi
        rw [length_take] at hi
        refine Finset.mem_image.mpr ⟨_,good i (by omega),?_⟩
        simp only [window,drop_take,take_take]
        rw [min_eq_left (show n ≤ n+1 by omega), min_eq_left (show n ≤ w.length-1-i by omega)]
      obtain ⟨p,c,d,hp,hc⟩ := ih _ _ card pre (by omega)
      have d' := d.join (.stop (w.drop (w.length-1)))
      rw [take_append_drop] at d'
      exact ⟨_,_,d',by omega,by rw [length_drop]; omega⟩

def bad (w : List A) (t : ℕ) (S : Finset (List A)) [DecidableEq A] : Finset ℕ :=
  (Finset.range (w.length+1)).filter fun i => i+t ≤ w.length ∧ window w t i ∉ S

theorem mem_bad [DecidableEq A] {t i : ℕ} {S : Finset (List A)} :
    i ∈ bad w t S ↔ i+t ≤ w.length ∧ window w t i ∉ S := by
  simp only [bad, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

/-- Splitting at the first forbidden occurrence also works for overlapping occurrences. -/
theorem split_bad [DecidableEq A] (t : ℕ) (S : Finset (List A)) (bound : S.card ≤ t)
    (pos : 0 < t) (ht : t ≤ L) (w : List A) (H : ℕ) (cap : (bad w t S).card ≤ H) :
    ∃ p c, Description L w p c ∧ p ≤ (H+1)*L ∧ c ≤ 3*((H+1)*L) := by
  by_cases ex : (bad w t S).Nonempty
  · let i := (bad w t S).min' ex
    have hi : i ∈ bad w t S := min'_mem _ ex
    have len := (mem_bad.mp hi).1
    have pre : Good (w.take i) t S := by
      intro j hj
      rw [length_take] at hj
      unfold window
      rw [drop_take,take_take,min_eq_left (show t ≤ i-j by omega)]
      by_contra fail
      have hm : i ≤ j := min'_le _ j (mem_bad.mpr ⟨by omega,fail⟩)
      omega
    have sub : (bad (w.drop (i+t)) t S).card ≤ ((bad w t S).erase i).card := by
      apply card_le_card_of_injOn (fun k => i+t+k)
      · intro k hk
        obtain ⟨a,b⟩ := mem_bad.mp hk
        rw [length_drop] at a
        change i+t+k ∈ (bad w t S).erase i
        apply mem_erase.mpr
        refine ⟨by omega,mem_bad.mpr ⟨by omega,?_⟩⟩
        simpa [window,drop_drop] using b
      · intro k _ j _ h
        exact Nat.add_left_cancel h
    rw [card_erase_of_mem hi] at sub
    obtain ⟨p,c,d,hp,hc⟩ := good_piece _ _ _ bound pre ht
    obtain ⟨r,b,z,hr,hb⟩ := split_bad t S bound pos ht (w.drop (i+t)) (H-1) (by omega)
    have hpH := card_pos.mpr ex
    rw [show H-1+1=H by omega] at hr hb
    have out := d.join (z.prepend (window w t i))
    unfold window at out
    rw [← append_assoc, ← take_add, take_append_drop] at out
    rw [Nat.add_mul,one_mul]
    exact ⟨_,_,out,by omega,by rw [length_take]; omega⟩
  · have good : Good w t S := by
      intro i hi
      by_contra fail
      exact ex ⟨i,mem_bad.mpr ⟨hi,fail⟩⟩
    obtain ⟨p,c,d,hp,hc⟩ := good_piece _ _ _ bound good ht
    rw [Nat.add_mul,one_mul]
    exact ⟨_,_,d,by omega,by omega⟩
termination_by H
decreasing_by have := card_pos.mpr ex; omega

end Woca
