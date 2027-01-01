module
public import Woca.Pack

@[expose] public section
namespace Woca.Counter
noncomputable section

def exchange (p q r : ℕ) := sweep false p q r ;;ₚ sweep true 1 1 0

theorem exchange_spec (p q r x : ℕ) (t : Pair) :
    Exec duo (exchange p q r) (pack false x 0) t ↔
      ∃ k, x = r+k*p ∧ t = pack false (k*q) 0 := by
  rw [exchange,Exec]
  constructor
  · rintro ⟨u,a,b⟩
    obtain ⟨k,m,rfl⟩ := (sweep_spec ..).mp a
    exact ⟨k,m,by simpa using (sweep_spec ..).mp b⟩
  rintro ⟨k,m,rfl⟩
  exact ⟨_,(sweep_spec ..).mpr ⟨k,m,rfl⟩,(sweep_spec ..).mpr ⟨k*q,by simp,by simp⟩⟩

def residueCheck (p r : ℕ) := exchange p p r ;;ₚ bulk (false,.inc) r

theorem residue_spec (p r x : ℕ) (t : Pair) :
    Exec duo (residueCheck p r) (pack false x 0) t ↔
      (∃ k, x = r+k*p) ∧ t = pack false x 0 := by
  rw [residueCheck,Exec]
  constructor
  · rintro ⟨u,a,b⟩
    obtain ⟨k,m,rfl⟩ := (exchange_spec ..).mp a
    exact ⟨⟨k,m⟩,by rw [(many_inc ..).mp b,add_comm,← m]⟩
  rintro ⟨⟨k,m⟩,rfl⟩
  exact ⟨_,(exchange_spec ..).mpr ⟨k,m,rfl⟩,(many_inc ..).mpr (by rw [add_comm,← m])⟩

def anyPositive (p : ℕ) : ℕ → Prog Letter
  | 0 => .atom (false,.inc) ;;ₚ .atom (false,.zero)
  | n+1 => .alt (residueCheck p (n+1)) (anyPositive p n)

theorem any_spec (p n x : ℕ) (t : Pair) :
    Exec duo (anyPositive p n) (pack false x 0) t ↔
      (∃ r, 0 < r ∧ r ≤ n ∧ ∃ k, x = r+k*p) ∧ t = pack false x 0 := by
  induction n with
  | zero => simp [anyPositive,Exec,duo,acts]; grind
  | succ n ih =>
    rw [anyPositive,Exec,residue_spec,ih]
    constructor
    · rintro (⟨h,rfl⟩ | ⟨⟨r,a,b,c⟩,rfl⟩)
      · exact ⟨⟨n+1,by omega,le_rfl,h⟩,rfl⟩
      exact ⟨⟨r,a,by omega,c⟩,rfl⟩
    rintro ⟨⟨r,a,b,c⟩,e⟩
    by_cases he : r = n+1
    · subst r; exact Or.inl ⟨c,e⟩
    exact Or.inr ⟨⟨r,a,by omega,c⟩,e⟩

theorem positive_spec {p : ℕ} (hp : 0 < p) (x : ℕ) (t : Pair) :
    Exec duo (anyPositive p (p-1)) (pack false x 0) t ↔ ¬ p ∣ x ∧ t = pack false x 0 := by
  rw [any_spec,Nat.dvd_iff_mod_eq_zero]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨r,a,b,k,rfl⟩
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    omega
  intro ne
  exact ⟨x%p,by omega,by have := Nat.mod_lt x hp; omega,x/p,by rw [mul_comm, Nat.mod_add_div]⟩

def dual (a : ℕ × Op) : Prog Letter :=
  let p := primeAt a.1
  match a.2 with
  | .inc => exchange 1 p 0
  | .dec => exchange p 1 0
  | .zero => anyPositive p (p-1)

def encodeStore (s : Store) := pack false (number s) 0

theorem dual_atom (a : ℕ × Op) (s : Store) (hs : small s) (t : Pair) :
    Exec duo (dual a) (encodeStore s) t ↔ ∃ u, reg a s u ∧ small u ∧ t = encodeStore u := by
  rcases a with ⟨i,o⟩
  have hp := (primeAt_prime i).pos
  cases o with
  | inc =>
    simp only [dual,encodeStore,exchange_spec,reg,acts,mul_one,zero_add]
    constructor
    · rintro ⟨k,e,rfl⟩
      exact ⟨_,⟨_,rfl,rfl⟩,hs.set _ _,by rw [number_inc hs,e]⟩
    rintro ⟨u,⟨b,rfl,rfl⟩,_,rfl⟩
    exact ⟨_,rfl,by rw [number_inc hs]⟩
  | dec =>
    simp only [dual,encodeStore,exchange_spec,reg,acts,mul_one,zero_add]
    constructor
    · rintro ⟨k,e,rfl⟩
      have ne : s i ≠ 0 := fun z => (number_zero hs i).mpr z ⟨k,by rw [mul_comm,e]⟩
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ne
      have m := Nat.eq_of_mul_eq_mul_right hp (e.symm.trans (number_dec hs hb))
      exact ⟨_,⟨b,hb,rfl⟩,hs.set _ _,by rw [m]⟩
    rintro ⟨u,⟨b,hb,rfl⟩,_,rfl⟩
    exact ⟨_,number_dec hs hb,rfl⟩
  | zero =>
    simp only [dual,encodeStore,positive_spec hp,number_zero hs,reg,acts]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨s,⟨_,⟨h,rfl⟩,by simpa [h] using (reset s i).symm⟩,hs,rfl⟩
    rintro ⟨u,⟨b,⟨h,rfl⟩,rfl⟩,_,rfl⟩
    exact ⟨h,by rw [← h,reset]⟩

theorem universal_pair : ∃ p : Prog Letter, ∀ c : Nat.Partrec.Code,
    (c.eval 0).Dom ↔ ∃ t, Exec duo p (pack false (2^Encodable.encode c) 0) t := by
  obtain ⟨p,h⟩ := universal_registers
  have closed : ∀ i s u, small s → reg i s u → small u := by
    rintro i s u k ⟨b,_,rfl⟩; exact k.set _ _
  have keep (p : Code) {s t} (k : small s) (e : Exec reg p s t) : small t := by
    induction p generalizing s t with
    | skip => rw [Exec] at e; exact e.symm ▸ k
    | atom i => exact closed _ _ _ k e
    | seq p q l r =>
      rw [Exec] at e
      obtain ⟨u,m,n⟩ := e
      exact r (l k m) n
    | alt p q l r => rw [Exec] at e; exact e.elim (l k) (r k)
    | star p g =>
      rw [Exec] at e
      induction e with
      | refl => exact k
      | tail _ a ih => exact g ih a
  refine ⟨expand dual p,fun c => ?_⟩
  rw [h,← initial_number]
  have e := simulate dual encodeStore small dual_atom closed p _ (initial_small (Encodable.encode c))
  constructor
  · rintro ⟨t,g⟩
    exact ⟨_,(e _).mpr ⟨t,g,keep _ (initial_small _) g,rfl⟩⟩
  rintro ⟨t,g⟩
  obtain ⟨u,k,_⟩ := (e _).mp g
  exact ⟨u,k⟩

end
end Woca.Counter
