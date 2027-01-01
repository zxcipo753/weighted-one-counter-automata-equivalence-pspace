module
public import Woca.Nullable

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F}
variable (P : Projection B Y)

omit [Fintype Q] [Fintype E] [Fintype A] in
theorem single_inside {x y : Head Q} {e : E}
    (one : ∀ {es}, B.Segment y es → B.Segment x (e::es)) :
    B.Inside x y (B.letter e).toList [] :=
  fun es d => ⟨e::es,one d,by simp [spells_cons],by simp⟩

omit [Fintype Q] [Fintype E] [Fintype A] in
theorem left_inside {x y z : Head Q} {e : E} {fs : List E}
    (two : ∀ {us vs}, B.Segment y us → B.Segment z vs → B.Segment x (e::(us++vs)))
    (k : B.Segment z fs) : B.Inside x y (B.letter e).toList (B.spells fs) :=
  fun es d => ⟨e::(es++fs),two d k,by simp [spells_cons,spells_add],by simp⟩

omit [Fintype Q] [Fintype E] [Fintype A] in
theorem right_inside {x y z : Head Q} {e : E} {es : List E}
    (two : ∀ {us vs}, B.Segment y us → B.Segment z vs → B.Segment x (e::(us++vs)))
    (d : B.Segment y es) : B.Inside x z ((B.letter e).toList ++ B.spells es) [] :=
  fun fs k => ⟨e::(es++fs),two d k,by simp [spells_cons,spells_add],by simp⟩

namespace Projection
theorem product (eq : B.Solves Y) {x y z : Head Q} {e : E} (h : B.Limited x)
    (two : ∀ {us vs}, B.Segment y us → B.Segment z vs → B.Segment x (e::(us++vs))) :
    Collect (Y y * Y z) (P.series y * P.series z) := by
  by_cases hy : B.Productive y
  · by_cases hz : B.Productive z
    · obtain ⟨es,d⟩ := hy
      obtain ⟨fs,k⟩ := hz
      exact (P.collect _ (h.child (left_inside @two k))).mul
        (P.collect _ (h.child (right_inside @two d)))
    rw [eq.destroy hz,(P.trimmed _ (Or.inr hz)).1,mul_zero,mul_zero]
    exact Collect.zero
  rw [eq.destroy hy,(P.trimmed _ (Or.inr hy)).1,zero_mul,zero_mul]
  exact Collect.zero

theorem continuation (eq : B.Solves Y) {s : Bool} {q : Q} {t : Option Q} {e : E}
    (h : B.Limited (s,q,t)) (ok : B.legal s q e) :
    Collect (B.afterEdge Y s e t) (B.afterEdge P.series s e t) := by
  unfold afterEdge
  cases m : B.move e with
  | down =>
    dsimp only
    split
    · simpa using Collect.constant (1 : WS A F)
    exact Collect.zero
  | stay => exact P.collect _ (h.child (single_inside (.flat ok m ·)))
  | up =>
    apply Collect.add
    · split
      · rename_i ht
        subst t
        exact P.collect _ (h.child (single_inside (.rise ok m ·)))
      exact Collect.zero
    apply Collect.total
    exact fun r _ => P.product eq h (.join ok m · ·)

theorem rule (eq : B.Solves Y) (s : Bool) (q : Q) (t : Option Q) (h : B.Limited (s,q,t)) :
    P.series (s,q,t) = B.base s q t • (1 : WS A F) +
      ∑ e ∈ B.outgoing s q, B.token e * B.afterEdge P.series s e t := by
  apply (P.collect _ h).unique
  rw [eq,stepMap]
  apply (Collect.constant _).add
  apply Collect.total
  exact fun e he => (Collect.mark _).mul (P.continuation eq h (mem_filter.mp he).2)

end Projection

variable (B)
def group (s : Bool) (m : Fin 3) (q r : Q) :=
  (B.outgoing s q).filter fun e => code (B.move e) = m ∧ B.dst e = r

def groupValue (s : Bool) (m : Move) (q r : Q) :=
  ∑ e ∈ B.group s (code m) q r, B.token e

theorem regroup_silent (Z : Head Q → WS A F) (s : Bool) (q : Q) (t : Option Q) :
    ∑ e ∈ B.outgoing s q, B.token e * B.afterEdge Z s e t =
    ∑ u, (B.groupValue s .down q u * (if t = some u then 1 else 0) +
          B.groupValue s .stay q u * Z (s,u,t) +
          B.groupValue s .up q u * ((if t = none then Z (true,u,none) else 0) +
             ∑ r, Z (true,u,some r) * Z (s,r,t))) := by
  simp only [groupValue,group,sum_filter,sum_mul,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single_of_mem (B.dst e) (mem_univ _)]
  · cases hm : B.move e <;> simp [afterEdge,hm,code]
  intro u _ ne
  simp [Ne.symm ne]

end
end Woca.Machine
