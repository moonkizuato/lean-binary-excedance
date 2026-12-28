module
public import WordBases.SingleStable

/-! A factorial obstruction for a full set of binomial rows. Only the
one-step identity for binomial coefficients is needed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n : ℕ}

def pascalWindow (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((k i+1).choose (j.val+1):ℤ)

def pascalBase (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((k i).choose j.val:ℤ)

theorem pascal_scale (k : Fin n → ℕ) :
    (↑(∏ j : Fin n, (j.val+1)):ℤ)*(pascalWindow k).det =
      (↑(∏ i, (k i+1)):ℤ)*(pascalBase k).det := by
  rw [Nat.cast_prod,Nat.cast_prod,← Matrix.det_mul_row,← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply,pascalWindow,pascalBase]
  rw [mul_comm,← Nat.cast_mul,← Nat.cast_mul,Nat.add_one_mul_choose_eq]

theorem pascal_dvd (k : Fin n → ℕ) (d : (pascalWindow k).det^2=1) :
    (∏ i, (k i+1)) ∣ ∏ j : Fin n, (j.val+1) := by
  have h : (↑(∏ i, (k i+1)):ℤ) ∣ (↑(∏ j : Fin n, (j.val+1)):ℤ) := by
    refine ⟨(pascalBase k).det*(pascalWindow k).det,?_⟩
    rw [← mul_assoc,← pascal_scale,mul_assoc,← sq,d,mul_one]
  exact_mod_cast h

theorem sorted_bound {k : Fin n → ℕ} (h : StrictMono k) (i : Fin n) :
    i.val ≤ k i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have g := h (Fin.castSucc_lt_succ (i:=i))
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at ih
      omega

/-- All labels occur exactly once, including the pure word (label zero). -/
theorem pascal_labels (k : Fin n → ℕ) (d : (pascalWindow k).det^2=1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, k (σ i)=i.val := by
  have inj : Function.Injective k := by
    intro i j e
    by_contra ne
    have eq : pascalWindow k i = pascalWindow k j := by
      funext t
      simp only [pascalWindow,Matrix.of_apply,e]
    rw [Matrix.det_zero_of_row_eq ne eq] at d
    norm_num at d
  let σ := Tuple.sort k
  have h : StrictMono (k ∘ σ) :=
    (Tuple.monotone_sort k).strictMono_of_injective (inj.comp σ.injective)
  have bound := Nat.le_of_dvd (prod_pos (fun i _ => Nat.succ_pos i.val)) (pascal_dvd k d)
  have hp : (∏ i, (k (σ i)+1)) = ∏ i, (k i+1) :=
    Equiv.prod_comp σ (fun i => k i+1)
  rw [← hp] at bound
  have lo (i : Fin n) : i.val ≤ k (σ i) := sorted_bound h i
  refine ⟨σ,fun i => ?_⟩
  by_contra ne
  apply (not_lt.mpr bound)
  exact prod_lt_prod₀ (fun j _ => Nat.succ_pos j.val) (fun j _ => Nat.succ_le_succ (lo j))
    ⟨i,mem_univ _,Nat.succ_lt_succ (lt_of_le_of_ne (lo i) (Ne.symm ne))⟩

end WordBases.Pieces.WindowPoly
