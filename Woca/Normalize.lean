module
public import Woca.Tables

@[expose] public section
namespace Woca.Machine.Projection
noncomputable section
open Finset PowerSeries Gap
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E] [Fintype Q] [Fintype A]
variable {B : Machine (Option A) Q E F} {Y : Head Q → Steps A F} (P : Projection B Y)
variable {s : Bool} {q : Q} {t : Option Q}

def crossed (s : Bool) (q : Q) (t : Option Q) (u r : Q) :=
  B.groupValue s .up q u * (P.series (true,u,some r) * P.series (s,r,t))

theorem fit_crossed (h : B.Limited (s,q,t))
    (ih : ∀ z, B.level z < B.level (s,q,t) → Fit P.tuple (P.tuple (idx z))) (r : Q) :
    Fit P.tuple (∑ u, P.crossed s q t u r) := by
  let d := fun u => P.tuple (st s .up q u) * P.tuple (idx (true,u,some r)) *
    P.tuple (idx (s,r,t))
  have dm : Fit P.tuple (∑ u, d u) := by
    dsimp only [d]
    rw [← sum_mul]
    exact Fit.prod _ (pair s q r) (idx (s,r,t))
  rw [← sub_add_cancel (∑ u, P.crossed s q t u r) (∑ u, d u),← sum_sub_distrib]
  apply Fit.add _ dm
  apply Fit.total
  intro u _
  rw [crossed,P.group_eq,P.body_eq (true,u,some r),P.body_eq (s,r,t)]
  apply Fit.cubic _ _ _ _ _ _ (P.fit_edge ..)
  · intro nz c
    obtain ⟨e,ok,m,rfl,a⟩ := B.silent_edge nz
    obtain ⟨fs,k,b⟩ := P.witness _ c
    apply P.fit_child ih h
    simpa only [a,b] using left_inside (x := (s,q,t)) (.join ok m · ·) k
  intro nz c
  obtain ⟨e,ok,m,rfl,a⟩ := B.silent_edge nz
  obtain ⟨es,k,b⟩ := P.witness _ c
  apply P.fit_child ih h
  have g := right_inside (x := (s,q,t)) (.join ok m · ·) k
  simpa only [a,b,List.nil_append] using g

theorem fit_series (eq : B.Solves Y) (h : B.Limited (s,q,t))
    (ih : ∀ z, B.level z < B.level (s,q,t) → Fit P.tuple (P.tuple (idx z))) :
    Fit P.tuple (P.series (s,q,t)) := by
  rw [P.rule eq s q t h,B.regroup_silent]
  apply (Fit.scalar _ _).add
  simp only [mul_add,mul_sum,sum_add_distrib]
  apply Fit.add
  · apply Fit.add
    · apply Fit.total
      intro u _
      split
      · rw [mul_one,P.group_eq]
        exact (Fit.scalar _ _).add (P.fit_edge ..)
      rw [mul_zero]; exact Fit.zero _
    apply Fit.total
    intro u _
    rw [P.group_eq,P.body_eq (s,u,t)]
    apply Fit.binary _ _ _ _ (P.fit_edge ..)
    intro nz
    obtain ⟨e,ok,m,rfl,a⟩ := B.silent_edge nz
    apply P.fit_child ih h
    nth_rw 1 [← a]
    exact single_inside (.flat ok m ·)
  apply Fit.add
  · apply Fit.total
    intro u _
    split
    · rename_i ht
      subst t
      rw [P.group_eq,P.body_eq (true,u,none)]
      apply Fit.binary _ _ _ _ (P.fit_edge ..)
      intro nz
      obtain ⟨e,ok,m,rfl,a⟩ := B.silent_edge nz
      apply P.fit_child ih h
      nth_rw 1 [← a]
      exact single_inside (.rise ok m ·)
    rw [mul_zero]; exact Fit.zero _
  rw [sum_comm]
  exact Fit.total _ _ fun r _ => P.fit_crossed h ih r

theorem fit_head (eq : B.Solves Y) (x : Head Q) : Fit P.tuple (P.tuple (idx x)) := by
  induction x using (measure B.level).wf.induction with
  | h x ih =>
    change Fit P.tuple (P.body x)
    by_cases h : B.Limited x
    · rcases x with ⟨s,q,t⟩
      exact (P.fit_series eq h ih).sub (Fit.scalar _ _)
    obtain ⟨a,b⟩ := P.trimmed _ (Or.inl h)
    rw [body,a,b,zero_smul,sub_zero]
    exact Fit.zero _

/-- Empty contributions are separated off; the strict decrease of level
eliminates the remaining linear dependencies on useful variables. -/
theorem normalized (eq : B.Solves Y) : ∃ b β, Proper b β P.tuple := by
  apply Fit.proper P.tuple_zero
  rintro (⟨s,m,q,r⟩ | ⟨s,q,r⟩ | ⟨s,q,t⟩ | k)
  · exact B.read_fit _ s m q r
  · exact P.fit_pair s q r
  · exact P.fit_head eq (s,q,t)
  exact Fit.zero _

end
end Woca.Machine.Projection
