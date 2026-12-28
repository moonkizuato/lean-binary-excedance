module
public import WordBases.FewStable

/-! A sharp bound on the largest index of a nonsingular binomial window.
Translation and deletion give a proof over the natural numbers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

private def stepMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i=j then 1 else 0) + if i.val+1=j.val then 1 else 0

private theorem step_det (n : ℕ) : (stepMatrix n).det=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_column_zero,sum_eq_single_of_mem 0 (mem_univ _)]
    · have h : (stepMatrix (n+1)).submatrix (0 : Fin (n+1)).succAbove Fin.succ =
          stepMatrix n := by
        ext i j
        simp [stepMatrix]
      rw [h,ih]
      simp [stepMatrix]
    intro i _ hi
    simp [stepMatrix,hi]

private theorem advance_base (k : Fin n → ℕ) :
    pascalBase (fun i => k i+1) = pascalBase k * stepMatrix n := by
  ext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ a =>
    rw [Matrix.mul_apply]
    cases j using Fin.cases with
    | zero =>
      simp [pascalBase,stepMatrix,mul_ite]
    | succ j =>
      have eq (i : Fin (a+1)) : (i.val=j.val) ↔ i=j.castSucc := by
        simp [Fin.ext_iff]
      simp [stepMatrix,mul_add,mul_ite,sum_add_distrib,eq,pascalBase,Nat.choose_succ_succ,
        add_comm]

theorem translate_base (k : Fin n → ℕ) (a : ℕ) :
    (pascalBase (fun i => k i+a)).det = (pascalBase k).det := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (fun i => k i+(a+1))=(fun i => (k i+a)+1) by rfl,advance_base,
      Matrix.det_mul,step_det,mul_one,ih]

def reduced (k : Fin (n+1) → ℕ) (i : Fin n) := k i.succ - (k 0+1)

theorem strict_reduced {k : Fin (n+1) → ℕ} (h : StrictMono k) :
    StrictMono (reduced k) := by
  intro i j e
  have a := h (Fin.succ_lt_succ_iff.mpr e)
  have b := h (Fin.succ_pos i)
  unfold reduced
  omega

theorem drop_base {k : Fin (n+1) → ℕ} (h : StrictMono k) :
    (pascalBase k).det = (pascalWindow (reduced k)).det := by
  let r := fun i => k i-k 0
  have e : k = fun i => r i+k 0 := by
    funext i
    exact (Nat.sub_add_cancel (h.monotone (Fin.zero_le i))).symm
  calc
    _ = (pascalBase r).det := (congrArg (fun t => (pascalBase t).det) e).trans (translate_base r (k 0))
    _ = _ := by
      rw [Matrix.det_succ_row_zero,sum_eq_single_of_mem 0 (mem_univ _)]
      · simp only [Fin.val_zero,pow_zero,pascalBase,Matrix.of_apply,Nat.choose_zero_right,
          Nat.cast_one,one_mul,Fin.succAbove_zero]
        congr 1
        ext i j
        have g := h (Fin.succ_pos i)
        have f : r i.succ=reduced k i+1 := by unfold r reduced;omega
        simp only [Matrix.submatrix_apply,Matrix.of_apply,pascalWindow,Fin.val_succ,f]
      intro i _ ne
      have g : (0 : ℕ) < i.val := Fin.pos_of_ne_zero ne
      simp only [r,pascalBase,Matrix.of_apply,Nat.sub_self,Nat.choose_eq_zero_of_lt g,
        Nat.cast_zero,mul_zero,zero_mul]

theorem volume_drop {k : Fin (n+1) → ℕ} (h : StrictMono k) :
    (n+1).factorial * volume k = (∏ i, (k i+1)) * volume (reduced k) := by
  rw [volume_scale,drop_base h]
  rfl

private def slope (n a : ℕ) := ∏ i : Fin n, (i.val+a+1)

private theorem slope_succ (n a : ℕ) : slope (n+1) a = slope n a * (n+a+1) := by
  rw [slope,Fin.prod_univ_castSucc]
  rfl

private theorem slope_factorial (n a : ℕ) :
    slope n a * a.factorial=(a+n).factorial := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope_succ,← Nat.add_assoc a n 1,Nat.factorial_succ,← ih]
    ring

private theorem slope_closed (n a : ℕ) :
    slope n a = n.factorial * (n+a).choose n := by
  apply Nat.mul_right_cancel (Nat.factorial_pos a)
  rw [slope_factorial,Nat.add_comm n a,← Nat.add_choose_mul_factorial_mul_factorial a n]
  ring

private theorem slope_split (n a b : ℕ) :
    slope n (a+b) * n.factorial ≤ slope n a * slope n b := by
  rw [← index_prod]
  unfold slope
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod (fun i _ => ?_)
  nlinarith [Nat.zero_le (a*b)]

private theorem gap_min {k : Fin (n+1) → ℕ} (h : StrictMono k)
    (i : Fin (n+1)) : i.val + k 0 ≤ k i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have g := h (Fin.castSucc_lt_succ (i:=i))
    simp only [Fin.val_succ]
    simp only [Fin.val_castSucc] at ih
    omega

private theorem slope_bound {k : Fin (n+1) → ℕ} (h : StrictMono k) :
    slope n (k 0) ≤ ∏ i : Fin n, (k i.castSucc+1) := by
  unfold slope
  apply prod_le_prod (fun i _ => ?_)
  exact Nat.succ_le_succ (gap_min h i.castSucc)

private theorem volume_induction {k : Fin n → ℕ} (h : StrictMono k)
    (a : ℕ) (endpt : ∀ i : Fin n, i.val+1=n → k i=i.val+a) :
    slope n a ≤ n.factorial * volume k := by
  induction n generalizing a with
  | zero => simp [volume,slope]
  | succ n ih =>
    have en : k (Fin.last n)=n+a := endpt (Fin.last n) rfl
    have hm : k 0 ≤ a := by
      have g := gap_min h (Fin.last n)
      rw [en,Fin.val_last] at g
      omega
    let b := a-k 0
    have split : a=k 0+b := by unfold b;omega
    have htail (i : Fin n) (e : i.val+1=n) : reduced k i=i.val+b := by
      have g := endpt i.succ (by rw [Fin.val_succ,e])
      rw [Fin.val_succ] at g
      unfold reduced
      omega
    have tail := ih (strict_reduced h) b htail
    have aux : slope n a ≤ slope n (k 0) * volume (reduced k) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
      calc
        _ = slope n (k 0+b) * n.factorial := by rw [← split]
        _ ≤ slope n (k 0) * slope n b := slope_split n (k 0) b
        _ ≤ slope n (k 0) * (n.factorial * volume (reduced k)) :=
          Nat.mul_le_mul_left _ tail
        _ = _ := by ring
    rw [volume_drop h,Fin.prod_univ_castSucc,en,slope_succ]
    calc
      _ ≤ slope n (k 0) * volume (reduced k) * (n+a+1) :=
        Nat.mul_le_mul_right _ aux
      _ ≤ (∏ i : Fin n, (k i.castSucc+1)) * volume (reduced k) * (n+a+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (slope_bound h))
      _ = _ := by ring

/-- A window of s rows and largest label L has volume at least (L+1 choose s). -/
theorem volume_span {k : Fin (n+1) → ℕ} (h : StrictMono k) :
    (k (Fin.last n)+1).choose (n+1) ≤ volume k := by
  let a := k (Fin.last n)-n
  have b := sorted_bound h (Fin.last n)
  rw [Fin.val_last] at b
  have e : n+1+a=k (Fin.last n)+1 := by unfold a;omega
  have endpt (i : Fin (n+1)) (top : i.val+1=n+1) : k i=i.val+a := by
    have eq : i=Fin.last n := by apply Fin.ext;rw [Fin.val_last];omega
    rw [eq,Fin.val_last]
    omega
  have g := volume_induction h a endpt
  rw [slope_closed,e] at g
  exact Nat.le_of_mul_le_mul_left g (Nat.factorial_pos _)

private theorem cubic_choose (s : ℕ) (big : 4≤s) :
    (s+1)*(s+2)<(s+3).choose s := by
  have g := Nat.add_choose_mul_factorial_mul_factorial 3 s
  rw [Nat.add_comm 3 s, Nat.factorial_succ (s+2), Nat.factorial_succ (s+1),
    Nat.factorial_succ s] at g
  have e : (s+3).choose s * 6=(s+3)*(s+2)*(s+1) := by
    apply Nat.mul_right_cancel (Nat.factorial_pos s)
    rw [show Nat.factorial 3=6 by decide] at g
    rw [g]
    ring
  have lt : 6*(s+2)*(s+1)<(s+3)*(s+2)*(s+1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) (by omega)
  nlinarith

/-- This bound is independent of the offset in a word problem. -/
theorem small_volume_labels {k : Fin (n+1) → ℕ} (h : StrictMono k)
    (big : 4≤n+1) (small : volume k ≤ (n+1+1)*(n+1+2)) (i : Fin (n+1)) :
    k i≤n+2 := by
  by_contra hi
  have g := h.monotone (Fin.le_last i)
  exact (not_lt.mpr small) ((cubic_choose _ big).trans_le
    ((Nat.choose_le_choose _ (show n+1+3≤k (Fin.last n)+1 by omega)).trans (volume_span h)))

end WordBases.Pieces.WindowPoly
