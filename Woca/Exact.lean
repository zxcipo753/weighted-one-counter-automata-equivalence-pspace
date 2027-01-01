module
public import Woca.Evaluate

@[expose] public section
namespace Woca.Machine
noncomputable section
open Finset PowerSeries
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype E]
variable (B : Machine (Option A) Q E F)

abbrev Test (Q F : Type*) := Q → ℕ → F

/-- All paths of exactly n moves, acting on an arbitrary continuation.
The grade counts both reading and silent moves. -/
def exactRun : ℕ → List A → Module.End F (Test Q F)
  | 0, [] => LinearMap.id
  | 0, _::_ => 0
  | n+1, [] => (B.run [none]).comp (exactRun n [])
  | n+1, a::x => (B.run [none]).comp (exactRun n (a::x)) +
      (B.run [some a]).comp (exactRun n x)

theorem exact_empty (n : ℕ) (g : Test Q F) :
    B.exactRun (n+1) [] g = B.exactRun n [] (B.run [none] g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B.run [none] (B.exactRun (n+1) [] g) = _
    rw [ih]
    rfl

theorem exact_last (n : ℕ) (a : A) (x : List A) (g : Test Q F) :
    B.exactRun (n+1) (x++[a]) g =
      B.exactRun n (x++[a]) (B.run [none] g) + B.exactRun n x (B.run [some a] g) := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => simp [exactRun]
    | cons b x => cases x <;> simp [exactRun]
  | succ n ih =>
    cases x with
    | nil =>
      change B.run [none] (B.exactRun (n+1) [a] g) +
        B.run [some a] (B.exactRun (n+1) [] g) = _
      rw [show [a] = [] ++ [a] from rfl,ih,exact_empty]
      simp only [List.nil_append,exactRun,LinearMap.add_apply,LinearMap.comp_apply,map_add]
      exact add_right_comm .. 
    | cons b x =>
      rw [List.cons_append,exactRun,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        ← List.cons_append,ih,ih,map_add,map_add,List.cons_append]
      simp only [exactRun,LinearMap.add_apply,LinearMap.comp_apply]
      exact add_add_add_comm ..

theorem exact_local (n : ℕ) (x : List A) (g f : Test Q F) (q : Q) (h : ℕ)
    (agree : ∀ r k, k ≤ h+n → g r k = f r k) :
    B.exactRun n x g q h = B.exactRun n x f q h := by
  induction n generalizing x q h with
  | zero =>
    cases x with
    | nil => exact agree _ _ le_rfl
    | cons => rfl
  | succ n ih =>
    have one (a : Option A) (w : List A) :
        B.run [a] (B.exactRun n w g) q h = B.run [a] (B.exactRun n w f) q h := by
      rw [run_cons,run_cons]
      apply sum_congr rfl
      intro e _
      have := (B.move e).bounds h
      rw [show B.run [] = LinearMap.id (M := Test Q F) (R := F) from rfl,
        LinearMap.id_apply,LinearMap.id_apply,ih _ _ _ (fun r k hk => agree r k (by omega))]
    cases x <;> simp only [exactRun,LinearMap.add_apply,LinearMap.comp_apply,Pi.add_apply,one]

variable [Fintype Q]

def post (x : List A) : Test Q F →ₗ[F] PowerSeries F where
  toFun g := PowerSeries.mk fun n => B.start (B.exactRun n x g)
  map_add' g f := by ext; simp
  map_smul' c g := by ext; simp

theorem post_coeff (n : ℕ) (x : List A) (g : Test Q F) :
    coeff n (B.post x g) = B.start (B.exactRun n x g) := by simp [post] 

theorem post_last (a : A) (x : List A) (g : Test Q F) :
    B.post (x++[a]) g = X * (B.post (x++[a]) (B.run [none] g) +
      B.post x (B.run [some a] g)) := by
  ext n
  cases n with
  | zero => cases x <;> simp [post_coeff,exactRun]
  | succ n => simp [post_coeff,exact_last]

end
end Woca.Machine
