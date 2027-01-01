module
public import Woca.Drain

@[expose] public section
namespace Woca.Acceptor
variable {A Q E : Type} (B : Acceptor (Option A) Q E) (w : List A)

theorem pad_success (q : Q) (es : List E) :
    (some q,B.pad es q 0) ∈ B.drain.unitWeight.successes w ↔
      (q,es) ∈ B.unitWeight.successes w := by
  rw [start_iff,start_iff,drain_walk,undo_pad,pad_labels]
  simp only [and_true]
  rfl

def sendPath (p : B.unitWeight.successes w) : B.drain.unitWeight.successes w :=
  ⟨(some p.val.1,B.pad p.val.2 p.val.1 0),(B.pad_success ..).mpr p.property⟩

theorem drain_bijective : Function.Bijective (B.sendPath w) := by
  constructor
  · rintro ⟨⟨q,u⟩,hu⟩ ⟨⟨r,v⟩,hv⟩ eq
    have e : (some q,B.pad u q 0) = (some r,B.pad v r 0) := congrArg Subtype.val eq
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain rfl := Option.some.inj a
    have k := congrArg undo b
    rw [undo_pad,undo_pad] at k
    subst v; rfl
  rintro ⟨⟨_|q,es⟩,h⟩
  · have e := ((B.drain.start_iff ..).mp h).1
    contradiction
  have k := ((B.drain_walk ..).mp ((B.drain.start_iff ..).mp h).2.1).2
  refine ⟨⟨(q,undo es),(B.pad_success ..).mp ?_⟩,Subtype.ext (Prod.ext rfl k)⟩
  rwa [k]

/-- Step indices and the initial state are retained in each tree. -/
def parses := B.drain.trees w

noncomputable def correspondence :
    B.parses w ≃ B.unitWeight.successes w :=
  (B.drain.treeEquiv B.drained w).trans (Equiv.ofBijective _ (B.drain_bijective w)).symm

def generated := (B.parses w).Nonempty

theorem generated_eq : B.generated = B.silentLanguage := by
  funext v
  apply propext
  exact Set.nonempty_coe_sort.symm.trans ((B.correspondence v).nonempty_congr.trans Set.nonempty_coe_sort)

def UniqueTrees := ∀ v, (B.parses v).Subsingleton

theorem unique_iff : B.UniqueTrees ↔ B.UniquePaths := by
  unfold UniqueTrees UniquePaths
  apply forall_congr'
  intro v
  rw [← Set.subsingleton_coe,← Set.subsingleton_coe]
  exact (B.correspondence v).subsingleton_congr

end Woca.Acceptor
