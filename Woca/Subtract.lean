module
public import Woca.Evaluate

@[expose] public section
namespace Woca.Machine
open Finset
variable {A Q E F S D : Type*} [Field F]
variable (B : Machine (Option A) Q E F) (C : Machine (Option A) S D F)
open scoped Classical

theorem sum_walk (es : List (E ⊕ D)) :
    (∀ q h, (B.difference C).walk es (.inl q) h ≠ 0 →
      ∃ u, es = u.map Sum.inl ∧ B.walk u q h ≠ 0 ∧ (B.difference C).spells es = B.spells u) ∧
    (∀ q h, (B.difference C).walk es (.inr q) h ≠ 0 →
      ∃ u, es = u.map Sum.inr ∧ C.walk u q h ≠ 0 ∧ (B.difference C).spells es = C.spells u) := by
  induction es with
  | nil => constructor <;> intro q h e <;> exact ⟨[],rfl,e,rfl⟩
  | cons e es ih =>
    obtain ⟨l,r⟩ := ih
    constructor <;> intro q h g <;> obtain ⟨ok,t⟩ := (walk_cons_iff ..).mp g
    · cases e with
      | inr e => simp [legal,difference] at ok
      | inl e =>
        obtain ⟨u,eu,nu,gu⟩ := l (B.dst e) _ t
        exact ⟨e::u,by simp [eu],(B.walk_cons_iff ..).mpr
          ⟨by simpa [legal,difference] using ok,nu⟩,by rw [spells_cons,spells_cons,gu]; rfl⟩
    cases e with
    | inl e => simp [legal,difference] at ok
    | inr e =>
      obtain ⟨u,eu,nu,gu⟩ := r (C.dst e) _ t
      exact ⟨e::u,by simp [eu],(C.walk_cons_iff ..).mpr
        ⟨by simpa [legal,difference] using ok,nu⟩,by rw [spells_cons,spells_cons,gu]; rfl⟩

theorem finite_difference (b : B.FiniteSuccess) (c : C.FiniteSuccess) :
    (B.difference C).FiniteSuccess := by
  intro w
  apply ((Set.Finite.image (fun p : Q × List E =>
    (Sum.inl (β := S) p.1,p.2.map (Sum.inl (β := D)))) (b w)).union
    (Set.Finite.image (fun p : S × List D =>
    (Sum.inr (α := Q) p.1,p.2.map (Sum.inr (α := E)))) (c w))).subset
  rintro ⟨q,es⟩ ⟨sp,nz⟩
  obtain ⟨a,t⟩ := mul_ne_zero_iff.mp nz
  cases q with
  | inl q =>
    obtain ⟨u,eu,nu,gu⟩ := (B.sum_walk C es).1 q 0 t
    exact Or.inl ⟨(q,u),⟨gu.symm.trans sp,mul_ne_zero a nu⟩,by simp [eu]⟩
  | inr q =>
    obtain ⟨u,eu,nu,gu⟩ := (B.sum_walk C es).2 q 0 t
    change -C.init q ≠ 0 at a
    exact Or.inr ⟨(q,u),⟨gu.symm.trans sp,mul_ne_zero (neg_ne_zero.mp a) nu⟩,by simp [eu]⟩

variable [Fintype E] [Fintype D] [DecidableEq A] [DecidableEq Q] [DecidableEq S]

theorem sum_bounded (n : ℕ) (w : List A) :
    (∀ q h, (B.difference C).bounded n w (.inl q) h = B.bounded n w q h) ∧
    (∀ q h, (B.difference C).bounded n w (.inr q) h = C.bounded n w q h) := by
  induction n generalizing w with
  | zero => constructor <;> intro q h <;> rfl
  | succ n ih =>
    constructor <;> intro q h <;>
      simp only [bounded,Fintype.sum_sum_type] <;>
      simp [stopValue,fires,consume,difference] <;> congr 1 <;>
      funext e
    · rw [← (ih _).1]; rfl
    rw [← (ih _).2]; rfl

variable [Fintype Q] [Fintype S]

theorem silent_difference (b : B.FiniteSuccess) (c : C.FiniteSuccess) :
    (B.difference C).silentValue = B.silentValue - C.silentValue := by
  funext w
  let m := Fintype.card Q + Fintype.card S
  let t := fuel m w.length
  have le : Fintype.card (Q ⊕ S) ≤ m := (Fintype.card_sum ..).le
  rw [Pi.sub_apply,← B.bounded_correct b w le_rfl (Nat.le_add_right _ (Fintype.card S)) le_rfl,
    ← C.bounded_correct c w le_rfl (Nat.le_add_left _ (Fintype.card Q)) le_rfl,
    ← bounded_correct _ (B.finite_difference C b c) w le_rfl le le_rfl]
  obtain ⟨l,r⟩ := B.sum_bounded C t w
  change (B.difference C).boundedValue t w = B.boundedValue t w - C.boundedValue t w
  simp only [boundedValue,Fintype.sum_sum_type,l,r]
  simp [difference,sub_eq_add_neg]

end Woca.Machine
