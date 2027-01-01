module
public import Woca.Design

@[expose] public section
namespace Woca.Gap
open Finset PowerSeries
noncomputable section
variable {A Q F : Type*} [Field F] [Fintype A] [Fintype Q]
variable {Y : Q → PowerSeries (Words A F)} {b : A → Q → F} {β : Q → Q → Q → F}

theorem word_cutoff {D : Type*} [Fintype D] [DecidableEq D] {k : ℕ}
    (sys : Proper b β Y) (l : Q → F) (T M : Fin (k+1) → A → Matrix D D F)
    (μ : D → D → F) (van : ∀ w : List A, w.length ≤ limit (Fintype.card Q * Fintype.card D ^ 2) k →
      wordValue Y l w = 0) : markedProfile T M Y l μ = 0 := by
  apply independent_gap_vanish T M sys
  intro n hn
  exact (through sys l n).mpr fun w hw => van w (hw ▸ hn)

omit [Fintype A] in
theorem detect {L p c : ℕ} {w : List A} (pos : 0 < L) (desc : Description L w p c)
    (l : Q → F) :
    ∃ k ≤ p+c, ∃ T M : Fin (k+1) → A → Matrix (Fin L) (Fin L) F,
      ∃ μ d, (coeff w.length (markedProfile T M Y l μ)).coeff d = wordValue Y l w := by
  classical
  obtain ⟨k,cap,h⟩ := describe F pos desc
  let u : Fin L := ⟨0,pos⟩
  obtain ⟨T,M,e,d,_,tr⟩ := h k 0 (by simp) u (fun _ => 0)
  let μ := fun i j => if i = u ∧ j = e then (1 : F) else 0
  refine ⟨k,cap,T,M,μ,d,?_⟩
  rw [marked_coeff]
  have test (P : Words A F) :
      (∑ i, ∑ j, μ i j • substitute (bidiag T M) P (0,i) (Fin.last k,j)) =
        substitute (bidiag T M) P (0,u) (Fin.last k,e) := by
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [μ,ite_smul]
    intro i _ ne
    simp [μ,ne]
  rw [test,tr.extract,wordValue]

variable [LinearOrder A]

theorem described_bound (sys : Proper b β Y) (l : Q → F) {f : List A → F}
    (agree : ∀ w : List A, w ≠ [] → wordValue Y l w = f w)
    (p b' : ℕ) (size : Fintype.card Q = grammarSize p) {w : List A} (first : First f w)
    {r c : ℕ} (desc : Description (block p b') w r c) (pr : r ≤ budget p b')
    (lc : c ≤ 3*budget p b') : w.length ≤ cutoff p b' := by
  by_cases hw : w = []
  · simp [hw]
  obtain ⟨k,hk,T,M,μ,d,eq⟩ := detect (Y := Y) (by unfold block; omega) desc l
  apply profile_detection T M sys l μ p b' _ size (Fintype.card_fin _) (by omega)
  · intro n hn
    apply (through sys l n).mpr
    intro v hv
    by_cases h : v = []
    · subst v
      simp [wordValue,output,coeff_zero_eq_constantCoeff,sys.zero]
    rw [agree _ h]
    exact first.2 v (by rw [earlier,List.shortlex_def]; exact Or.inl (hv ▸ hn))
  intro bad
  apply first.1
  rw [← agree _ hw,← eq,bad]
  rfl

/-- The two structural inputs to the witness theorem are kept separate:
the automaton disjoint sum supplies the description, the quadratic system
supplies the length bound. No detecting test is an input. -/
theorem realtime_system_bound {S E R D : Type*} [Fintype S] [Fintype E] [Fintype R] [Fintype D]
    (B : Machine A S E F) (C : Machine A R D F) (ne : B.value ≠ C.value)
    (sys : Proper b β Y) (l : Q → F)
    (agree : ∀ w : List A, w ≠ [] → wordValue Y l w = (B.value - C.value) w)
    (size : Fintype.card Q = grammarSize (Fintype.card S + Fintype.card R)) :
    let p := Fintype.card S + Fintype.card R
    ∃ w, First (B.value - C.value) w ∧ w.length ≤ cutoff p 1 ∧
      ∃ r c, Description (block p 1) w r c ∧ r ≤ budget p 1 ∧ c ≤ 3*budget p 1 := by
  intro p
  obtain ⟨w,h,r,c,d,hr,hc⟩ := B.first_description C ne
  exact ⟨w,h,described_bound sys l agree p 1 size h d hr hc,r,c,d,hr,hc⟩

end
end Woca.Gap
