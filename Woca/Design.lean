module
public import Woca.Trace

@[expose] public section
namespace Woca.Gap
open Finset
noncomputable section
variable {A D F : Type*} [Field F] [DecidableEq A] [DecidableEq D]

inductive Follow (T : A → Matrix D D F) : D → List A → D → Prop
  | nil (u) : Follow T u [] u
  | cons {u v e w} (a : A) (step : ∀ x y, T x u y = if x = a ∧ y = v then 1 else 0)
      (tail : Follow T v w e) : Follow T u (a::w) e

variable {k L : ℕ}

theorem Trace.replace {T M T' M' : Fin (k+1) → A → Matrix D D F}
    {i : Fin (k+1)} {u e : D} {w : List A} {d : Fin (k+1) →₀ ℕ}
    (tr : Trace T M e i u w d)
    (ht : ∀ j, i ≤ j → T' j = T j) (hm : ∀ j, i ≤ j → M' j = M j) :
    Trace T' M' e i u w d := by
  induction tr with
  | stop => exact .stop
  | stay a h _ ih => exact .stay a (by rw [ht _ le_rfl]; exact h) (ih ht hm)
  | mark a n h _ ih =>
    exact .mark a n (by rw [hm _ le_rfl]; exact h)
      (ih (fun j hj => ht j (by omega)) (fun j hj => hm j (by omega)))

theorem Follow.extend {T M : Fin (k+1) → A → Matrix D D F} {i : Fin (k+1)}
    {u v e : D} {w z : List A} {d : Fin (k+1) →₀ ℕ} (run : Follow (T i) u w v)
    (tr : Trace T M e i v z d) : ∃ f, Trace T M e i u (w ++ z) f := by
  induction run with
  | nil => exact ⟨_,tr⟩
  | cons a step _ ih =>
    obtain ⟨_,h⟩ := ih tr
    exact ⟨_,.stay a step h⟩

/-- An entry at the start of a description may have an arbitrary incoming gap
matrix. Only its outgoing mark is needed. -/
def Layout (F D : Type*) [Field F] [DecidableEq D] (n : ℕ) (w : List A) :=
  ∀ k (i : Fin (k+1)), i.val+n = k → ∀ u : D, ∀ R : A → Matrix D D F,
    ∃ T M e d, T i = R ∧ Trace T M e i u w d

variable {w z : List A} {n : ℕ}

theorem empty_layout (F D : Type*) [Field F] [DecidableEq D] : Layout F D 0 ([] : List A) := by
  intro k i hi u R
  have e : i = Fin.last k := Fin.ext hi
  subst i
  exact ⟨fun _ => R,fun _ _ => 0,u,0,rfl,.stop⟩

theorem Layout.prepend (h : Layout F D n z) (a : A) {R : A → Matrix D D F}
    {u v : D} (run : Follow R u w v) : Layout F D (n+1) (a::(w++z)) := by
  intro k i hi b S
  let j : Fin (k+1) := ⟨i.val+1,by omega⟩
  have next : j.val = i.val+1 := rfl
  obtain ⟨T,M,e,d,eq,tr⟩ := h k j (by omega) v R
  rw [← eq] at run
  obtain ⟨f,tf⟩ := run.extend tr
  let T' := Function.update T i S
  let M' := Function.update M i (fun x => Matrix.of fun _ y => if x = a ∧ y = u then 1 else 0)
  refine ⟨T',M',e,f,by simp [T'],.mark (v := u) a next (by simp [M']) ?_⟩
  exact tf.replace (fun r hr => Function.update_of_ne (by omega) _ _)
    (fun r hr => Function.update_of_ne (by omega) _ _)

theorem Layout.literal [Nonempty D] (h : Layout F D n z) (w : List A) :
    Layout F D (n+w.length) (w++z) := by
  induction w with
  | nil => simpa
  | cons a w ih =>
    simpa [Nat.add_assoc] using ih.prepend a (Follow.nil (T := fun _ : A => (0 : Matrix D D F))
      (Classical.choice (inferInstance : Nonempty D)))

def position (u : List A) (hu : 0 < u.length) (cap : u.length ≤ L) (n : ℕ) : Fin L :=
  ⟨n%u.length,lt_of_lt_of_le (Nat.mod_lt _ hu) cap⟩

def cycleTest (F : Type*) [Field F] (u : List A) (hu : 0 < u.length) (cap : u.length ≤ L)
    (a : A) : Matrix (Fin L) (Fin L) F := Matrix.of fun i j =>
  if u[i.val]? = some a ∧ j = position u hu cap (i.val+1) then 1 else 0

theorem follow_cycle (F : Type*) [Field F] (u : List A) (hu : 0 < u.length) (cap : u.length ≤ L)
    (n : ℕ) (w : List A) (agree : ∀ i < w.length, w[i]? = u[(n+i)%u.length]?) :
    ∃ v, Follow (cycleTest F u hu cap) (position u hu cap n) w v := by
  induction w generalizing n with
  | nil => exact ⟨_,.nil _⟩
  | cons a w ih =>
    obtain ⟨v,h⟩ := ih (n+1) (fun i hi => by
      simpa [show n+1+i = n+(i+1) by omega] using agree (i+1) (by simp [hi]))
    have head : u[n%u.length]? = some a := by simpa using (agree 0 (by simp)).symm
    refine ⟨_,.cons a ?_ h⟩
    intro x y
    simp [cycleTest,position,head,Nat.mod_add_mod,eq_comm]

omit [DecidableEq A] in
theorem copies_index (u : List A) (e i : ℕ) (hi : i < (copies u e).length) :
    (copies u e)[i]? = u[i%u.length]? := by
  induction e generalizing i with
  | zero => simp [copies] at hi
  | succ e ih =>
    rw [copies,List.length_append] at hi
    rw [copies]
    by_cases le : i < u.length
    · rw [List.getElem?_append_left le,Nat.mod_eq_of_lt le]
    rw [List.getElem?_append_right (by omega),ih _ (by omega)]
    have he : (i-u.length)%u.length = i%u.length := by
      rw [← Nat.add_mod_right (i-u.length),Nat.sub_add_cancel (by omega)]
    rw [he]

theorem Layout.power (h : Layout F (Fin L) n z) (u : List A) (hu : 0 < u.length)
    (cap : u.length ≤ L) (e : ℕ) (pos : 0 < e) : Layout F (Fin L) (n+1) (copies u e ++ z) := by
  obtain ⟨a,w,eq⟩ : ∃ a w, copies u e = a::w := by
    cases e with
    | zero => omega
    | succ e => cases u with
      | nil => simp at hu
      | cons a t => exact ⟨a,t++copies (a::t) e,rfl⟩
  obtain ⟨v,run⟩ := follow_cycle F u hu cap 1 w (fun i hi => by
    have hi' : i+1 < (copies u e).length := by simp [eq,hi]
    simpa [eq,Nat.add_comm] using copies_index u e (i+1) hi')
  rw [eq,List.cons_append]
  exact h.prepend a run

theorem describe (F : Type*) [Field F] (pos : 0 < L) {p c : ℕ} (d : Description L w p c) :
    ∃ k ≤ p+c, Layout F (Fin L) k w := by
  have : Nonempty (Fin L) := ⟨⟨0,pos⟩⟩
  induction d with
  | stop v => exact ⟨v.length,by omega,by simpa using (empty_layout F (Fin L)).literal v⟩
  | more v u e hu he _ ih =>
    obtain ⟨k,b,h⟩ := ih
    rw [List.append_assoc]
    exact ⟨k+1+v.length,by omega,(h.power u hu.1 hu.2 e he).literal v⟩

end
end Woca.Gap
