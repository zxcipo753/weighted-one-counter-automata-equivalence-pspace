module
public import Woca.Fit

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A]
variable (B : Machine (Option A) Q E F)

def silentPart (s : Bool) (m : Move) (q r : Q) :=
  ∑ e ∈ B.group s (code m) q r, if B.letter e = none then B.weight e else 0

def readPart (s : Bool) (m : Fin 3) (q r : Q) : WS A F :=
  ∑ e ∈ B.group s m q r, if B.letter e = none then 0 else B.token e

omit [Fintype Q] [Fintype A] in
theorem silent_edge {s : Bool} {m : Move} {q r : Q} (nz : B.silentPart s m q r ≠ 0) :
    ∃ e, B.legal s q e ∧ B.move e = m ∧ B.dst e = r ∧ (B.letter e).toList = [] := by
  obtain ⟨e,he,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨k,z,t⟩ := mem_filter.mp he
  refine ⟨e,(mem_filter.mp k).2,?_,t,?_⟩
  · cases hm : B.move e <;> cases m <;> simp_all [code]
  split at h
  · rename_i a; rw [a]; rfl
  contradiction

omit [Fintype Q] in
theorem group_expand (s : Bool) (m : Move) (q r : Q) :
    B.groupValue s m q r = B.silentPart s m q r • (1 : WS A F) + B.readPart s (code m) q r := by
  rw [groupValue,silentPart,readPart,sum_smul,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split
  · rename_i h; simp [token,h]
  simp

omit [Fintype Q] in
theorem read_fit {V : Type*} [Fintype V] (Z : V → WS A F) (s : Bool) (m : Fin 3) (q r : Q) :
    Fit Z (B.readPart s m q r) := by
  apply Fit.total
  intro e _
  cases h : B.letter e with
  | none => simp; exact Fit.zero Z
  | some a =>
    simp only [reduceCtorEq,ite_false,token,h]
    exact Fit.atom Z _

omit [Fintype Q] in
theorem read_empty (s : Bool) (m : Fin 3) (q r : Q) :
    constantCoeff (B.readPart s m q r) = 0 := by
  rw [readPart,map_sum]
  apply sum_eq_zero
  intro e _
  cases h : B.letter e <;> simp [token,h,terminal]

namespace Projection
variable {B} {Y : Head Q → Steps A F} (P : Projection B Y)

def body (x : Head Q) := P.series x - P.empty x • (1 : WS A F)

def tuple : Vars Q → WS A F
  | .inl (s,m,q,r) => B.readPart s m q r
  | .inr (.inl (s,q,r)) => ∑ u, B.readPart s (code .up) q u * P.body (true,u,some r)
  | .inr (.inr (.inl (s,q,t))) => P.body (s,q,t)
  | .inr (.inr (.inr _)) => 0

def idx (x : Head Q) : Vars Q := varH x.1 x.2.1 x.2.2

theorem body_eq (x : Head Q) :
    P.series x = P.empty x • (1 : WS A F) + P.tuple (idx x) := by
  simp [tuple,idx,varH,body]

theorem tuple_zero (i : Vars Q) : constantCoeff (P.tuple i) = 0 := by
  rcases i with ⟨s,m,q,r⟩ | ⟨s,q,r⟩ | ⟨s,q,t⟩ | k <;>
    simp [tuple,body,read_empty,P.scalar]

theorem group_eq (s : Bool) (m : Move) (q r : Q) :
    B.groupValue s m q r = B.silentPart s m q r • (1 : WS A F) + P.tuple (st s m q r) :=
  B.group_expand s m q r

theorem fit_edge (s : Bool) (m : Move) (q r : Q) :
    Fit P.tuple (P.tuple (st s m q r)) := B.read_fit P.tuple s (code m) q r

theorem fit_pair (s : Bool) (q r : Q) :
    Fit P.tuple (P.tuple (pair s q r)) := by
  change Fit P.tuple (∑ u, B.readPart s (code .up) q u * P.body (true,u,some r))
  apply Fit.total
  exact fun u _ => Fit.prod _ (st s .up q u) (varH true u (some r))

theorem fit_child {x y : Head Q}
    (ih : ∀ z, B.level z < B.level x → Fit P.tuple (P.tuple (idx z)))
    (h : B.Limited x) (g : B.Inside x y [] []) : Fit P.tuple (P.tuple (idx y)) := by
  by_cases hy : B.Productive y
  · obtain ⟨es,d⟩ := hy
    obtain ⟨fs,k,_⟩ := g es d
    exact ih _ (h.less k g)
  obtain ⟨a,b⟩ := P.trimmed _ (Or.inr hy)
  change Fit P.tuple (P.body y)
  rw [body,a,b,zero_smul,sub_zero]
  exact Fit.zero _

end Projection
end
end Woca.Machine
