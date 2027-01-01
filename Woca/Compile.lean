module
public import Woca.Registers

@[expose] public section
namespace Woca.Counter
open List (Vector)
open List.Vector
variable {n m k j : ℕ}

def readArgs (a : Fin n → ℕ) (s : Store) := List.Vector.ofFn fun i => s (a i)

theorem read_same {s t : Store} {a : Fin n → ℕ} (lt : ∀ i, a i < k)
    (ag : Agrees k s t) : readArgs a t = readArgs a s := by
  unfold readArgs
  exact congrArg List.Vector.ofFn (funext fun i => ag _ (lt i))

def Builds (f : List.Vector ℕ n → ℕ) := ∀ (a : Fin n → ℕ) (k : ℕ), (∀ i, a i < k) →
  ∃ p, Computes k p fun s => f (readArgs a s)

/-- Move the result from a temporary register to the caller's output. -/
def restore (k j : ℕ) := if k = j then Prog.skip else clearReg k ;;ₚ transferReg j k

theorem restore_spec (le : k ≤ j) : Computes k (restore k j) fun s => s j := by
  intro s
  unfold restore
  split
  · rename_i e; exact ⟨s,Done.refl _,fun _ _ => rfl,by rw [e]⟩
  rename_i ne
  refine ⟨_,(clear_done _ _).seq (transfer_done (Ne.symm ne) _),?_,?_⟩
  · intro i h
    simp [sets,show i ≠ k by omega,show i ≠ j by omega]
  simp [sets,Ne.symm ne]

theorem build_args (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Builds (g i))
    (a : Fin m → ℕ) (lt : ∀ i, a i < k) :
    ∃ p, ∀ s, ∃ t, Works p s t ∧ Agrees k s t ∧
      ∀ i, t (k+i.val) = g i (readArgs a s) := by
  induction n with
  | zero => exact ⟨.skip,fun s => ⟨s,Done.refl _,fun _ _ => rfl,fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (fun i => g i.castSucc) (fun i => hg _)
    obtain ⟨q,hq⟩ := hg (Fin.last n) a (k+n) (fun i => by have := lt i; omega)
    refine ⟨p ;;ₚ q,fun s => ?_⟩
    obtain ⟨t,r,h,e⟩ := hp s
    obtain ⟨u,z,d,l⟩ := hq t
    refine ⟨u,r.seq z,fun i hi => (d _ (by omega : i < k+n)).trans (h i hi),?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.val_last,l,read_same lt h]
    | cast i => exact (d (k+i.val) (by omega)).trans (e i)

theorem Builds.comp {f : List.Vector ℕ n → ℕ} (hf : Builds f) (g : Fin n → List.Vector ℕ m → ℕ)
    (hg : ∀ i, Builds (g i)) : Builds (fun v => f (List.Vector.ofFn fun i => g i v)) := by
  intro a k lt
  obtain ⟨p,hp⟩ := build_args g hg a lt
  obtain ⟨q,hq⟩ := hf (fun i => k+i.val) (k+n) (fun i => by omega)
  refine ⟨p ;;ₚ q ;;ₚ restore k (k+n),fun s => ?_⟩
  obtain ⟨t,r,h,e⟩ := hp s
  obtain ⟨u,z,d,l⟩ := hq t
  obtain ⟨v,w,c,b⟩ := restore_spec (Nat.le_add_right k n) u
  refine ⟨v,r.seq (z.seq w),fun i hi => (c i hi).trans ((d i (by omega)).trans (h i hi)),?_⟩
  simp only [b,l]
  exact congrArg f (congrArg List.Vector.ofFn (funext e))

def recBody (k : ℕ) (p : Code) := p ;;ₚ restore (k+2) (k+3) ;;ₚ inc (k+1)

theorem iterates (f : Store → ℕ) {p : Code} (hp : Computes (k+3) p f)
    (v : ℕ → ℕ) (s : Store)
    (step : ∀ t, Agrees k s t → t (k+2) = v (t (k+1)) → f t = v (t (k+1)+1))
    (t : Store) (ag : Agrees k s t) (inv : t (k+2) = v (t (k+1))) :
    ∃ u, Works (repeatAt k (recBody k p)) t u ∧ Agrees k s u ∧
      u (k+2) = v (t (k+1)+t k) := by
  generalize he : t k = l
  induction l generalizing t with
  | zero => exact ⟨t,loop_zero _ he,ag,inv⟩
  | succ l ih =>
    let a := sets t k l
    have ca : Agrees k s a := fun i hi => by simp [a,hi.ne,ag i hi]
    have pre : a (k+2) = v (a (k+1)) := by simpa [a] using inv
    obtain ⟨b,rb,hb,eb⟩ := hp a
    obtain ⟨c,rc,hc,ec⟩ := restore_spec (show k+2 ≤ k+3 by omega) b
    dsimp only at ec
    let d := sets c (k+1) (c (k+1)+1)
    have cd : Agrees k s d := fun i hi => by
      rw [show d i = c i from sets_diff _ _ (by omega),hc i (by omega),hb i (by omega),ca i hi]
    have tick : d (k+1) = a (k+1)+1 := by
      simp only [d,sets_self,hc (k+1) (by omega),hb (k+1) (by omega)]
    have inv' : d (k+2) = v (d (k+1)) := by
      rw [tick,show d (k+2) = c (k+2) from sets_diff _ _ (by omega),ec,eb,step _ ca pre]
    have fuel : d k = l := by
      rw [show d k = c k from sets_diff _ _ (by omega),hc k (by omega),hb k (by omega)]
      exact sets_self ..
    obtain ⟨u,ru,cu,eu⟩ := ih d cd inv' fuel
    refine ⟨u,loop_succ he (rb.seq (rc.seq (inc_done _ _))) ru,cu,?_⟩
    rw [eu,tick,show a (k+1) = t (k+1) from sets_diff _ _ (by omega)]
    congr 1; omega

end Woca.Counter
