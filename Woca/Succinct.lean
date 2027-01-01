module
public import Woca.SilentBound

@[expose] public section
namespace Woca.Succinct
variable {A : Type} {K N : ℕ}

abbrev Row (A : Type) (K N : ℕ) := (Fin K → Option A) × Fin (N+2)
abbrev Code (A : Type) (K N : ℕ) := Fin K → Option (Row A K N)

def unpack (x : Fin K → Option A) := (List.ofFn x).filterMap id

theorem unpack_le (x : Fin K → Option A) : (unpack x).length ≤ K :=
  (List.length_filterMap_le id (List.ofFn x)).trans (by simp)

theorem pack (u : List A) (h : u.length ≤ K) : ∃ x : Fin K → Option A, unpack x = u := by
  induction K generalizing u with
  | zero =>
    have : u = [] := by simpa using h
    exact ⟨fun _ => none,by simp [unpack,this]⟩
  | succ k ih =>
    cases u with
    | nil => exact ⟨fun _ => none,by simp [unpack]⟩
    | cons a u =>
      obtain ⟨x,hx⟩ := ih u (by simpa using h)
      refine ⟨Fin.cons (some a) x,?_⟩
      simpa [unpack,List.ofFn_succ] using hx

def width (r : Row A K N) := (unpack r.1).length * r.2.val

def size : List (Row A K N) → ℕ
  | [] => 0
  | r::rs => width r + size rs

def read : List (Row A K N) → ℕ → Option A
  | [], _ => none
  | r::rs, i => if i < width r then
      (unpack r.1)[i % (unpack r.1).length]? else read rs (i-width r)

/-- Specification only. No expanded word is used by the decision procedure. -/
def expand : List (Row A K N) → List A
  | [] => []
  | r::rs => copies (unpack r.1) r.2.val ++ expand rs

theorem period_len (u : List A) (e : ℕ) : (copies u e).length = u.length * e := by
  induction e with
  | zero => simp [copies]
  | succ e ih => rw [copies,List.length_append,ih,Nat.mul_succ,add_comm]

theorem exact_size (rs : List (Row A K N)) : (expand rs).length = size rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [expand,List.length_append,period_len,ih]; rfl

theorem exact_read (rs : List (Row A K N)) (i : ℕ) : read rs i = (expand rs)[i]? := by
  induction rs generalizing i with
  | nil => simp [read,expand]
  | cons r rs ih =>
    rw [read,expand]
    have eq : (copies (unpack r.1) r.2.val).length = width r := period_len .. 
    split
    · rename_i h
      rw [List.getElem?_append_left (eq.symm ▸ h),Gap.copies_index _ _ _ (eq.symm ▸ h)]
    rename_i h
    rw [List.getElem?_append_right (by omega),eq,ih]

theorem width_bound (r : Row A K N) : width r ≤ K*(N+1) :=
  Nat.mul_le_mul (unpack_le _) (Nat.le_of_lt_succ r.2.isLt)

theorem total_bound (rs : List (Row A K N)) : size rs ≤ rs.length*(K*(N+1)) := by
  induction rs with
  | nil => simp [size]
  | cons r rs ih =>
    rw [size,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (width_bound r)

theorem represent {L r c : ℕ} {w : List A} (g : Description L w r c)
    (h : w.length ≤ N) (cap : r+c ≤ K) :
    ∃ rs : List (Row A K N), expand rs = w ∧ rs.length ≤ 2*r+1 := by
  induction g with
  | stop v =>
    obtain ⟨x,hx⟩ := pack v (K := K) (by omega)
    exact ⟨[(x,⟨1,by omega⟩)],by simp [expand,copies,hx],by simp⟩
  | @more v u e w r c short pos tail ih =>
    simp only [List.length_append,period_len] at h
    obtain ⟨rs,hs,ls⟩ := ih (by omega) (by omega)
    obtain ⟨x,hx⟩ := pack v (K := K) (by omega)
    obtain ⟨y,hy⟩ := pack u (K := K) (by omega)
    have := Nat.le_mul_of_pos_left e short.1
    refine ⟨(x,⟨1,by omega⟩)::(y,⟨e,by omega⟩)::rs,?_,?_⟩
    · simp [expand,hx,hy,hs,copies]
    simp only [List.length_cons]; omega

def slots (p : ℕ) := 4*budget p p + 1

theorem cover {w : List A} {p r c N : ℕ} (g : Description (block p p) w r c)
    (h : w.length ≤ N) (a : r ≤ budget p p) (b : c ≤ 3*budget p p) :
    ∃ x : Code A (slots p) N, expand (unpack x) = w := by
  obtain ⟨rs,hs,len⟩ := represent (K := slots p) g h (by unfold slots; omega)
  obtain ⟨x,hx⟩ := pack rs (K := slots p) (len.trans (by unfold slots; omega))
  exact ⟨x,by rw [hx,hs]⟩

end Woca.Succinct
