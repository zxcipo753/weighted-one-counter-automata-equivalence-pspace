module
public import Woca.SilentBound

@[expose] public section
namespace Woca

/-- An indexed first-return tree. The two children in a rise are respectively
the segment above the level and the segment following its matching down step. -/
inductive Tree (E : Type)
  | empty
  | stay (e : E) (tail : Tree E)
  | rise (e : E) (inside : Tree E) (down : E) (tail : Tree E)

def Tree.edges {E} : Tree E → List E
  | .empty => []
  | .stay e t => e::t.edges
  | .rise e u d t => e::(u.edges ++ d::t.edges)

namespace Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E)

inductive Parse : Bool → Q → Q → Tree E → Prop
  | empty {s q} : Parse s q q .empty
  | stay {s q r e t} (ok : B.unitWeight.legal s q e) (m : B.move e = .stay)
      (k : Parse s (B.dst e) r t) : Parse s q r (.stay e t)
  | rise {s q r e u d t} (ok : B.unitWeight.legal s q e) (m : B.move e = .up)
      (first : Parse true (B.dst e) (B.src d) u)
      (back : B.unitWeight.legal true (B.src d) d) (down : B.move d = .down)
      (last : Parse s (B.dst d) r t) : Parse s q r (.rise e u d t)

def Boundary : List E → Prop
  | [] => True
  | e::_ => B.move e = .down

def ZeroEnd := ∀ q, B.accepts q true = false

variable {B} {s : Bool} {q r : Q} {t : Tree E}

theorem Parse.unique (g : B.Parse s q r t) {r' t'} (k : B.Parse s q r' t')
    {x y : List E} (bx : B.Boundary x) (byy : B.Boundary y)
    (same : t.edges ++ x = t'.edges ++ y) : t = t' ∧ r = r' ∧ x = y := by
  induction g generalizing r' t' x y with
  | empty =>
    cases k with
    | empty => exact ⟨rfl,rfl,same⟩
    | stay _ m _ =>
      rw [Tree.edges,List.nil_append] at same
      rw [same,Tree.edges,List.cons_append,Boundary,m] at bx
      contradiction
    | rise _ m _ _ _ _ =>
      rw [Tree.edges,List.nil_append] at same
      rw [same,Tree.edges,List.cons_append,Boundary,m] at bx
      contradiction
  | stay ok m _ ih =>
    cases k with
    | empty =>
      simp only [Tree.edges,List.nil_append] at same
      rw [← same,List.cons_append,Boundary,m] at byy
      contradiction
    | stay _ _ h =>
      simp only [Tree.edges,List.cons_append,List.cons.injEq] at same
      obtain ⟨rfl,e⟩ := same
      obtain ⟨rfl,rfl,rfl⟩ := ih h bx byy e
      exact ⟨rfl,rfl,rfl⟩
    | rise _ m' _ _ _ _ =>
      simp only [Tree.edges,List.cons_append,List.cons.injEq] at same
      grind
  | rise ok m _ back down _ il ir =>
    cases k with
    | empty =>
      simp only [Tree.edges,List.nil_append] at same
      rw [← same,List.cons_append,Boundary,m] at byy
      contradiction
    | stay _ m' _ =>
      simp only [Tree.edges,List.cons_append,List.cons.injEq] at same
      grind
    | rise _ _ a _ b c =>
      simp only [Tree.edges,List.cons_append,List.cons.injEq,List.append_assoc] at same
      obtain ⟨rfl,e⟩ := same
      obtain ⟨rfl,_,f⟩ := il a (x := _::_) (y := _::_) down b e
      obtain ⟨rfl,eq⟩ := List.cons.inj f
      obtain ⟨rfl,rfl,rfl⟩ := ir c bx byy eq
      exact ⟨rfl,rfl,rfl⟩

theorem Parse.extend (g : B.Parse s q r t) (z : Option Q) (es : List E)
    (k : B.unitWeight.Segment (s,r,z) es) :
    B.unitWeight.Segment (s,q,z) (t.edges ++ es) := by
  induction g generalizing z es with
  | empty => exact k
  | stay ok m _ ih => exact .flat ok m (ih _ _ k)
  | @rise s q r e u d t ok m _ back down _ il ir =>
    rw [Tree.edges,List.cons_append,List.append_assoc,List.cons_append]
    have inner := il _ _ (.drop back down)
    rw [show u.edges ++ d :: (t.edges ++ es) =
      (u.edges ++ [d]) ++ (t.edges ++ es) by simp]
    exact .join ok m inner (ir _ _ k)

def Recognized (B : Acceptor (Option A) Q E) (x : Machine.Head Q) (es : List E) :=
  match x.2.2 with
  | none => x.1 = false ∧ ∃ r t, B.Parse false x.2.1 r t ∧ t.edges = es ∧ B.accepts r false = true
  | some r => x.1 = true ∧ ∃ d t, B.Parse true x.2.1 (B.src d) t ∧
      B.unitWeight.legal true (B.src d) d ∧ B.move d = Move.down ∧
      B.dst d = r ∧ t.edges ++ [d] = es

theorem recognize (z : B.ZeroEnd) {x : Machine.Head Q} {es : List E}
    (h : B.unitWeight.Segment x es) : B.Recognized x es := by
  induction h with
  | @stop s q g =>
    cases s with
    | false => exact ⟨rfl,q,.empty,.empty,rfl,by simpa [unitWeight] using g⟩
    | true => simp [unitWeight,z q] at g
  | @drop s q e ok m =>
    have hs := ok.2.2.1 m
    subst s
    have src : B.src e = q := ok.1
    subst q
    exact ⟨rfl,e,.empty,.empty,ok,m,rfl,rfl⟩
  | @flat s q e a es ok m _ ih =>
    cases a with
    | none =>
      obtain ⟨rfl,r,t,h,rfl,k⟩ := ih
      exact ⟨rfl,r,_,.stay ok m h,rfl,k⟩
    | some a =>
      obtain ⟨rfl,d,t,h,hd,md,rd,rfl⟩ := ih
      exact ⟨rfl,d,_,.stay ok m h,hd,md,rd,rfl⟩
  | rise _ _ _ ih => exact (Bool.false_ne_true (Eq.symm ih.1)).elim
  | @join s q e r a es fs ok m _ _ il ir =>
    obtain ⟨_,d,u,h,hd,md,rfl,rfl⟩ := il
    cases a with
    | none =>
      obtain ⟨rfl,b,t,k,rfl,endp⟩ := ir
      exact ⟨rfl,b,_,.rise ok m h hd md k,by simp [Tree.edges],endp⟩
    | some a =>
      obtain ⟨rfl,b,t,k,hb,mb,rb,rfl⟩ := ir
      exact ⟨rfl,b,_,.rise ok m h hd md k,hb,mb,rb,by simp [Tree.edges]⟩

variable (B)

def trees (w : List A) : Set (Q × Tree E) :=
  {p | B.initial p.1 = true ∧
    (∃ r, B.Parse false p.1 r p.2 ∧ B.accepts r false = true) ∧ B.unitWeight.spells p.2.edges = w}

theorem start_iff (w : List A) (q : Q) (es : List E) :
    (q,es) ∈ B.unitWeight.successes w ↔
    B.initial q = true ∧ B.unitWeight.walk es q 0 ≠ 0 ∧ B.unitWeight.spells es = w := by
  simp only [Machine.successes,Set.mem_ofPred_eq,Machine.mass,mul_ne_zero_iff]
  have k : B.unitWeight.init q ≠ 0 ↔ B.initial q = true := by simp [unitWeight]
  rw [k]; tauto

def flatten (w : List A) (p : B.trees w) : B.unitWeight.successes w :=
  ⟨(p.val.1,p.val.2.edges),by
    obtain ⟨i,⟨r,g,h⟩,s⟩ := p.property
    refine (B.start_iff ..).mpr ⟨i,(B.unitWeight.accepted_iff ..).mpr ?_,s⟩
    simpa only [List.append_nil] using
      g.extend none [] (.stop (by simp [unitWeight,h]))⟩

theorem flatten_bijective (z : B.ZeroEnd) (w : List A) : Function.Bijective (B.flatten w) := by
  constructor
  · rintro ⟨⟨q,t⟩,i,⟨r,g,h⟩,s⟩ ⟨⟨q',t'⟩,j,⟨r',g',h'⟩,s'⟩ e
    have ee : (q,t.edges) = (q',t'.edges) := congrArg Subtype.val e
    obtain ⟨rfl,k⟩ := Prod.mk.inj ee
    obtain ⟨eq,_,_⟩ := g.unique g' (x := []) (y := []) trivial trivial (by simp [k])
    change t = t' at eq
    subst t'; rfl
  rintro ⟨⟨q,es⟩,p⟩
  obtain ⟨i,h,s⟩ := (B.start_iff ..).mp p
  obtain ⟨_,r,t,g,rfl,e⟩ := recognize z ((B.unitWeight.accepted_iff ..).mp h)
  exact ⟨⟨(q,t),i,⟨r,g,e⟩,s⟩,rfl⟩

noncomputable def treeEquiv (z : B.ZeroEnd) (w : List A) :
    B.trees w ≃ B.unitWeight.successes w := Equiv.ofBijective _ (B.flatten_bijective z w)

end Acceptor
end Woca
