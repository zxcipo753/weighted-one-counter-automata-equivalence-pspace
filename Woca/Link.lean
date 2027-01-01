module
public import Woca.Resolve

@[expose] public section
namespace Woca.Machine
open Gap PowerSeries Finset FreeMonoid
noncomputable section
open scoped Classical
variable {A Q E F : Type*} [Field F] [Fintype Q] [Fintype E] [Fintype A]
variable (B : Machine A Q E F) (Y : Vars Q → WS A F)

def readWord (w : List A) : WS A F →ₗ[F] F where
  toFun f := (coeff w.length f).coeff (ofList w)
  map_add' f g := by simp
  map_smul' c f := by simp

theorem read_terminal (a : A) (w : List A) (f : A → F) (g : WS A F) :
    readWord (a::w) (terminal f * g) = f a * readWord w g := by
  have h : coeff (w.length+1) (X*g) = coeff w.length g := by
    simp
  simp only [terminal,readWord,LinearMap.coe_mk,AddHom.coe_mk,List.length_cons,mul_assoc,
    coeff_C_mul,h,ofList_cons,Finset.sum_mul,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · exact MonoidAlgebra.coeff_single_mul_mul _ _ _ _
  intro b _ ne
  apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
  intro d e
  have he := congrArg (fun t => (toList t).head?) e
  exact ne (by simpa using he)

omit [Fintype A] in
theorem read_one (a : A) (w : List A) : readWord (F := F) (a::w) 1 = 0 := by
  simp [readWord,coeff_one]

omit [Fintype A] in
theorem regroup (a : A) (q : Q) (n : ℕ) (m : Move) (g : Q → F) :
    (∑ r, B.weightBy (decide (0<n)) (code m) q r a * g r) =
      ∑ e ∈ univ.filter (B.enabled a q n), if code (B.move e) = code m then
        B.weight e * g (B.dst e) else 0 := by
  have he : B.enabled a q (if decide (0<n) then 1 else 0) = B.enabled a q n := by
    funext e
    cases n <;> simp [enabled]
  simp only [weightBy,he,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : code (B.move e) = code m
  · simp [h,ite_mul]
  simp [h]

theorem read_cont (eq : ∀ x, Y x = B.rules Y x) (w : List A) (n : ℕ) (q : Q) :
    readWord w (B.cont Y n q) = B.run w B.finish q n := by
  induction w generalizing n q with
  | nil =>
    rw [cont_eq B Y eq]
    simp [readWord,run,finish,coeff_zero_eq_constantCoeff,letterStep,terminal]
  | cons a w ih =>
    rw [cont_eq B Y eq,run_cons]
    simp only [map_add,map_smul,read_one,mul_zero,zero_add,map_sum,letterStep,read_terminal,ih,
      smul_eq_mul]
    rw [regroup,regroup,regroup,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases h : B.move e <;> simp [code,Move.next]

def select : Vars Q → F
  | .inr (.inr (.inl (false,q,none))) => B.init q
  | _ => 0

omit [Fintype A] [Fintype E] in
theorem select_eq : Gap.output Y B.select = ∑ q, B.init q • Y (varH false q none) := by
  simp [Gap.output,Vars,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_option,select,varH]

theorem presentation (eq : ∀ x, Y x = B.rules Y x) (w : List A) (ne : w ≠ []) :
    wordValue Y B.select w = B.value w := by
  change readWord w (Gap.output Y B.select) = _
  rw [B.select_eq,map_sum,value,start_sum]
  apply sum_congr rfl
  intro q _
  rw [map_smul,← B.read_cont Y eq]
  cases w with
  | nil => contradiction
  | cons a w => simp [cont,glue,full,read_one]

variable [LinearOrder A] {R D : Type*} [Fintype R] [Fintype D]

theorem realtime_bound (C : Machine A R D F) (ne : B.value ≠ C.value) :
    let p := Fintype.card Q + Fintype.card R
    ∃ w, First (B.value - C.value) w ∧ w.length ≤ cutoff p 1 ∧
      ∃ r c, Description (block p 1) w r c ∧ r ≤ budget p 1 ∧ c ≤ 3*budget p 1 := by
  let M := B.difference C
  obtain ⟨b,β,Z,sys,eq⟩ := realize M.rules M.rules_form
  apply realtime_system_bound B C ne sys M.select
  · intro w hw
    rw [M.presentation Z eq w hw,difference_value]
  rw [vars_size,Fintype.card_sum]

end
end Woca.Machine
