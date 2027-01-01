module
public import Woca.Primitive

@[expose] public section
namespace Woca.Counter
open Encodable Denumerable Nat.Partrec.Code Relation

def probe (n k : ℕ) :=
  bif (evaln k (ofNat Nat.Partrec.Code n) 0).isSome then 0 else 1

theorem primitive_probe : Primrec₂ probe := by
  show Primrec (fun p : ℕ × ℕ => probe p.1 p.2)
  exact Primrec.cond (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat _).comp Primrec.fst)).pair (Primrec.const 0))))
    (Primrec.const 0) (Primrec.const 1)

theorem probe_test (c : Nat.Partrec.Code) :
    (eval c 0).Dom ↔ ∃ k, probe (encode c) k = 0 := by
  rw [Part.dom_iff_mem]
  simp only [evaln_complete,probe,ofNat_encode]
  rw [exists_comm]
  exact exists_congr fun k => by cases evaln k c 0 <;> simp

def initialStore (n : ℕ) : Store := sets (fun _ => 0) 0 n

theorem guess (n k : ℕ) :
    Exec reg (.star (inc 1)) (initialStore n) (sets (initialStore n) 1 k) := by
  rw [Exec]
  induction k with
  | zero =>
    have e : sets (initialStore n) 1 0 = initialStore n := by
      funext i; simp only [initialStore,sets]; split_ifs <;> grind
    rw [e]
  | succ k ih =>
    apply ih.tail
    rw [inc_done _ _ _]
    funext i; simp only [sets]; split_ifs <;> grind

theorem guess_preserves {n : ℕ} {s : Store}
    (h : Exec reg (.star (inc 1)) (initialStore n) s) : s 0 = n := by
  rw [Exec] at h
  induction h with
  | refl => exact sets_self ..
  | tail _ a ih =>
    rw [(inc_done _ _ _).mp a]
    exact ih

theorem probe_code : ∃ p : Code, Computes 2 p fun s => probe (s 0) (s 1) := by
  have h := build_prim (Nat.Primrec'.prim_iff₂.mpr primitive_probe)
  obtain ⟨p,hp⟩ := h (fun i => i.val) 2 (fun i => i.isLt)
  exact ⟨p,by simpa [readArgs] using hp⟩

theorem universal_registers : ∃ p : Code, ∀ c : Nat.Partrec.Code,
    (eval c 0).Dom ↔ ∃ t, Exec reg p (initialStore (encode c)) t := by
  obtain ⟨p,hp⟩ := probe_code
  refine ⟨.star (inc 1) ;;ₚ p ;;ₚ zero 2,fun c => ?_⟩
  rw [probe_test]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨u,d,_,a⟩ := hp (sets (initialStore (encode c)) 1 k)
    have hz : u 2 = 0 := a.trans h
    exact ⟨sets u 2 0,by
      rw [Exec]
      exact ⟨_,guess _ k,by rw [Exec]; exact ⟨u,(d _).mpr rfl,
        by simp [zero,Exec,reg,acts,hz]⟩⟩⟩
  rintro ⟨t,r⟩
  rw [Exec] at r
  obtain ⟨s,g,r⟩ := r
  rw [Exec] at r
  obtain ⟨v,e,h⟩ := r
  obtain ⟨u,d,_,a⟩ := hp s
  have hz : v 2 = 0 := by
    simp [zero,Exec,reg,acts] at h
    exact h.1
  rw [(d _).mp e,a] at hz
  exact ⟨s 1,by simpa only [guess_preserves g] using hz⟩

end Woca.Counter
