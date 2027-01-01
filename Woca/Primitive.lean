module
public import Woca.Compile

@[expose] public section
namespace Woca.Counter
open List.Vector
variable {n : ℕ}

theorem read_cons (i : ℕ) (a : Fin n → ℕ) (s : Store) :
    readArgs (Fin.cons i a : Fin (n+1) → ℕ) s = s i ::ᵥ readArgs a s := by
  apply List.Vector.ext
  intro j
  cases j using Fin.cases <;> simp [readArgs]

theorem Builds.prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Builds f) (hg : Builds g) :
    Builds (fun v : List.Vector ℕ (n+1) =>
      Nat.rec (f v.tail) (fun i b => g (i ::ᵥ b ::ᵥ v.tail)) v.head) := by
  intro a k lt
  let b : Fin n → ℕ := fun i => a i.succ
  have lo : ∀ i, b i < k := fun i => lt i.succ
  let c : Fin (n+2) → ℕ := Fin.cons (k+1) (Fin.cons (k+2) b)
  have lc (i) : c i < k+3 := by
    cases i using Fin.cases with
    | zero => simp [c]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [c]
      | succ i => simp [c]; have := lo i; omega
  obtain ⟨p,hp⟩ := hf b (k+2) (fun i => by have := lo i; omega)
  obtain ⟨q,hq⟩ := hg c (k+3) lc
  refine ⟨copyReg (a 0) k ;;ₚ clearReg (k+1) ;;ₚ p ;;ₚ repeatAt k (recBody k q) ;;ₚ
    restore k (k+2),fun s => ?_⟩
  let v : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f (readArgs b s)) (fun i z => g (i ::ᵥ z ::ᵥ readArgs b s))
  obtain ⟨s₁,r₁,h₁,e₁⟩ := copy_computes (lt 0) s
  let s₂ := sets s₁ (k+1) 0
  have h₂ : Agrees k s s₂ := fun i hi => (sets_diff _ _ (by omega : i ≠ k+1)).trans (h₁ i hi)
  obtain ⟨s₃,r₃,h₃,e₃⟩ := hp s₂
  have start : s₃ (k+1) = 0 := (h₃ _ (by omega : k+1 < k+2)).trans (sets_self ..)
  have fuel : s₃ k = s (a 0) := (h₃ k (by omega)).trans ((sets_diff _ _ (by omega : k ≠ k+1)).trans e₁)
  have inv : s₃ (k+2) = v (s₃ (k+1)) := by
    rw [start]; change s₃ (k+2) = f (readArgs b s); simpa only [read_same lo h₂] using e₃
  have step (t) (ag : Agrees k s t) (h : t (k+2) = v (t (k+1))) :
      g (readArgs c t) = v (t (k+1)+1) := by
    simp only [c,read_cons,h,read_same lo ag]
    rfl
  obtain ⟨u,ru,hu,eu⟩ := iterates _ hq v s step s₃ (fun i hi =>
    (h₃ i (by omega)).trans (h₂ i hi)) inv
  obtain ⟨t,rt,ht,et⟩ := restore_spec (show k ≤ k+2 by omega) u
  refine ⟨t,r₁.seq ((clear_done _ _).seq (r₃.seq (ru.seq rt))),fun i hi =>
    (ht i hi).trans (hu i hi),?_⟩
  rw [start,fuel,zero_add] at eu
  simp only [et,eu,v,b,readArgs,head_ofFn,tail_ofFn]

theorem build_prim {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Builds f := by
  induction h with
  | zero =>
    intro _ k _
    exact ⟨clearReg k,fun s => ⟨_,clear_done k s,fun i hi => sets_diff _ _ hi.ne,sets_self ..⟩⟩
  | succ =>
    intro a k lt
    refine ⟨copyReg (a 0) k ;;ₚ inc k,fun s => ?_⟩
    obtain ⟨t,r,d,e⟩ := copy_computes (lt 0) s
    exact ⟨_,r.seq (inc_done _ _),fun i hi => (sets_diff _ _ hi.ne).trans (d i hi),
      by simp [e,readArgs]⟩
  | get i =>
    intro a k lt
    exact ⟨_,by simpa only [readArgs,get_ofFn] using copy_computes (lt i)⟩
  | comp g _ _ hf hg => exact hf.comp g hg
  | prec _ _ hf hg => exact hf.prec hg

end Woca.Counter
