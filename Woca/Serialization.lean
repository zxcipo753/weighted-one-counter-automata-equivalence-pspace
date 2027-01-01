module
public import Woca.Threshold

@[expose] public section
namespace Woca.Counter
namespace Serialization
noncomputable section

/-- Names, initial flag, final flag at this sign, sign, symbol, target, displacement. -/
abbrev Name := Bool × Option (ℕ × ℕ)
abbrev Row := Name × Bool × Bool × Bool × ℕ × Name × ℕ
abbrev Table := List Row

def number {X : Type} [Fintype X] (x : X) := (Fintype.equivFin X x).val

theorem number_inj {X : Type} [Fintype X] : Function.Injective (number (X := X)) :=
  fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)

def displacement : Move → ℕ
  | .down => 0
  | .stay => 1
  | .up => 2

variable {S E Q : Type}

def record (B : Acceptor Input S E) (label : S → Name) (e : E) : Row :=
  (label (B.src e),B.initial (B.src e),B.accepts (B.src e) (B.test e),
   B.test e,number (B.letter e),label (B.dst e),displacement (B.move e))

/-- A fully populated table with one instruction per state, sign and symbol.
All states, including sinks, appear as sources. -/
def Lists (B : Acceptor Input S E) (t : Table) :=
  (∀ q b a, ∃! e, B.src e = q ∧ B.test e = b ∧ B.letter e = a) ∧
    ∃ label : S → Name, Function.Injective label ∧ ∀ x, x ∈ t ↔ ∃ e, record B label e = x

def universalTable := (Finset.univ (α := Unit × Bool × Input)).toList.map
    (record (universal Input) (fun _ => (false,none)))

theorem universal_lists : Lists (universal Input) universalTable := by
  refine ⟨?_,fun _ => (false,none),fun _ _ _ => Subsingleton.elim _ _,?_⟩
  · intro q b a
    exact ⟨(q,b,a),⟨rfl,rfl,rfl⟩,fun _ g => Prod.ext g.1 (Prod.ext g.2.1 g.2.2)⟩
  intro x
  simp [universalTable]

variable [Fintype Q] [DecidableEq Q] (d : Control Q)

def state (n : ℕ) : Bool × State Q n → Name
  | (i,none) => (i,none)
  | (i,some (q,k)) => (i,some (number q,k.val))

omit [DecidableEq Q] in
theorem state_inj (n : ℕ) : Function.Injective (state (Q := Q) n) := by
  rintro ⟨i,_|⟨q,k⟩⟩ ⟨j,_|⟨r,l⟩⟩ h <;>
    simp [state,number_inj.eq_iff,Fin.val_inj] at h ⊢ <;> exact h

def sinkRow (i b : Bool) (a : Input) : Row :=
  ((i,none),false,true,b,number a,(i,none),1)

def emit (i : Bool) (q : Q) (b : Bool) (a : Input) (n k : ℕ) : Row :=
  let active := ((i,some (number q,k)),decide (q = d.start ∧ k=n),!(decide (k=0) && d.accept q))
  let go := fun (t : Name) (m : ℕ) =>
    (active.1,active.2.1,active.2.2,b,number a,t,m)
  match a with
  | none =>
    if k=0 then go (i,none) 1
    else go (i,some (number q,k-1)) (if i then 1 else 2)
  | some a =>
    if k=0 ∧ legalFor a i b then go (i,some (number (d.next q a),k)) (displacement (localMove a i))
    else go (i,none) 1

theorem emit_record (n : ℕ) (k : Fin (n+1)) (i : Bool) (q : Q) (b : Bool) (a : Input) :
    record (historyUnion d n) (state n) ((i,some (q,k)),b,a) = emit d i q b a n k.val := by
  cases a <;>
    simp [record,historyUnion,both,Device.acceptor,unionDevice,checker,state,emit,nextState,
      Fin.ext_iff,-Fin.val_eq_zero_iff] <;> split_ifs <;> cases i <;> rfl

abbrev Index (Q : Type) := Bool × Option Q × Bool × Input

def rows (n : ℕ) : Index Q → Table
  | (i,none,b,a) => [sinkRow i b a]
  | (i,some q,b,a) => (List.range (n+1)).map (emit d i q b a n)

def listing (n : ℕ) : Table := (Finset.univ (α := Index Q)).toList.flatMap (rows d n)

theorem represents (n : ℕ) : Lists (historyUnion d n) (listing d n) := by
  refine ⟨?_,state n,state_inj n,?_⟩
  · intro q b a
    exact ⟨(q,b,a),⟨rfl,rfl,rfl⟩,fun _ g => Prod.ext g.1 (Prod.ext g.2.1 g.2.2)⟩
  intro x
  simp only [listing,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,_|q,b,a⟩,h⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨((i,none),b,a),rfl⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨((i,some (q,⟨k,List.mem_range.mp hk⟩)),b,a),emit_record ..⟩
  rintro ⟨⟨⟨i,_|⟨q,k⟩⟩,b,a⟩,rfl⟩
  · exact ⟨(i,none,b,a),List.mem_singleton_self _⟩
  exact ⟨(i,some q,b,a),List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,(emit_record ..).symm⟩⟩

end
end Serialization
end Woca.Counter
