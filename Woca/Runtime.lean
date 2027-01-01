module
public import Woca.Capacity

@[expose] public section
namespace Woca.Space.Process
variable {X : Type} (p : Process X)

/-- Tail iteration of the transition function. The counter is in binary. -/
def drive : ℕ → p.State → Option X :=
  Nat.rec (fun _ => none) (fun _ rec s => Sum.casesOn (p.step s) some rec)

theorem drive_zero (p : Process X) (s : p.State) : p.drive 0 s = none := rfl

theorem drive_succ (p : Process X) (n : ℕ) (s : p.State) :
    p.drive (n + 1) s = Sum.casesOn (p.step s) some (p.drive n) := rfl

def Exact (s : p.State) (x : X) (n : ℕ) :=
  p.drive n s = some x ∧ ∀ m < n, p.drive m s = none

variable {p} {s : p.State} {x : X} {n k : ℕ}

theorem Run.exact (h : p.Run s x) : ∃ n, p.Exact s x n := by
  induction h with
  | done e =>
    refine ⟨1,by simp [drive_succ,e],?_⟩
    intro m lt
    have : m=0 := by omega
    rw [this,drive_zero]
  | next e _ ih =>
    obtain ⟨n,a,b⟩ := ih
    refine ⟨n+1,by simp [drive_succ,e,a],?_⟩
    intro m lt
    cases m with
    | zero => rfl
    | succ m => simpa [drive_succ,e] using b m (by omega)

theorem Exact.shorten (h : p.Exact s x n) (hk : 0 < k) (le : k ≤ n) :
    ∃ t, p.Exact t x k := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n+1
    · subst k; exact ⟨s,h⟩
    obtain ⟨a,b⟩ := h
    rw [drive_succ] at a
    cases u : p.step s with
    | inl y =>
      have g := b 1 (by omega)
      simp [drive_succ,u] at g
    | inr t =>
      refine ih (s := t) ⟨by simpa [u] using a,?_⟩ (by omega)
      intro j l
      simpa [drive_succ,u] using b (j+1) (by omega)

theorem Exact.fits (h : p.Exact s x n) (f : Fits p.State k) : n ≤ 2^k := by
  have g (i : Fin n) := h.shorten (k := i.val+1) (by omega) i.isLt
  choose t ht using g
  have inj : Function.Injective t := by
    intro i j e
    have u := ht i
    rw [e] at u
    rcases lt_trichotomy i.val j.val with a|a|a
    · have z := (ht j).2 (i.val+1) (by omega)
      rw [u.1] at z
      contradiction
    · exact Fin.ext a
    have z := u.2 (j.val+1) (by omega)
    rw [(ht j).1] at z
    contradiction
  obtain ⟨d,hd⟩ := f
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective t inj).trans hd

theorem drive_mono (h : p.drive n s = some x) (hk : n ≤ k) :
    p.drive k s = some x := by
  induction n generalizing s k with
  | zero => simp [drive_zero] at h
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [drive_succ] at h ⊢
      cases z : p.step s <;> simp only [z] at h
      · exact h
      exact ih h (by omega)

theorem bounded_time (h : p.Returns x) (f : Fits p.State k) :
    p.drive (2^k) p.start = some x := by
  obtain ⟨n,g⟩ := Run.exact h
  exact drive_mono g.1 (g.fits f)

end Woca.Space.Process
