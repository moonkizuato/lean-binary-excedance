module
public import WordBases.PascalSpan

/-! Scaled binomial columns allow integral interpolation. Evaluating a
monic polynomial vanishing at all heavy rows gives an exact divisibility
for a minor in which one of the initial columns is replaced. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def fallingColumn (x j : ℕ) : ℤ :=
  ((j+1).factorial:ℤ) * ((x+1).choose (j+1):ℤ)

private theorem step_column (x j : ℕ) :
    ((x:ℤ)-j)*fallingColumn x j = fallingColumn x (j+1) := by
  have e : ((x:ℤ)-(j:ℤ)) * ((x+1).choose (j+1):ℤ) =
      ((j:ℤ)+2) * ((x+1).choose (j+2):ℤ) := by
    by_cases h : j≤x
    · rw [mul_comm ((j:ℤ)+2),show (j:ℤ)+2=↑(j+1+1) by push_cast;ring,
        ← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul,
        show x+1-(j+1)=x-j by omega,Nat.cast_sub h,mul_comm]
    rw [Nat.choose_eq_zero_of_lt (show x+1<j+1 by omega),
      Nat.choose_eq_zero_of_lt (show x+1<j+2 by omega)]
    simp
  unfold fallingColumn
  rw [mul_left_comm,e,Nat.factorial_succ (j+1),Nat.cast_mul]
  push_cast
  ring

private def mul_factor (a n : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  (if j=n+1 then 0 else ((j:ℤ)-a)*f j) + if j=0 then 0 else f (j-1)

private theorem expand_factor (a n x : ℕ) (f : ℕ → ℤ) :
    ((x:ℤ)-a)*(∑ j ∈ range (n+1), f j*fallingColumn x j) =
      ∑ j ∈ range (n+2), mul_factor a n f j * fallingColumn x j := by
  unfold mul_factor
  simp only [add_mul,sum_add_distrib]
  rw [sum_range_succ (n:=n+1),sum_range_succ' (n:=n+1)]
  simp only [ite_true,zero_mul,add_zero,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have g : i≠n+1 := (mem_range.mp hi).ne
  rw [ite_eq_right g,← step_column]
  ring

private theorem monic_falling (k : Fin n → ℕ) :
    ∃ f : ℕ → ℤ, f n=1 ∧ ∀ x : ℕ,
      ((x:ℤ)+1)*(∏ i, ((x:ℤ)-k i)) =
      ∑ j ∈ range (n+1), f j*fallingColumn x j := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,rfl,fun x => ?_⟩
    simp [fallingColumn]
  | succ n ih =>
    obtain ⟨f,h,e⟩ := ih (fun i => k i.succ)
    refine ⟨mul_factor (k 0) n f,by simp [mul_factor,h],fun x => ?_⟩
    rw [← expand_factor,← e,Fin.prod_univ_succ]
    ring

private theorem reduce_column (k : Fin n → ℕ) {r : ℕ} (hr : n≤r) :
    ∃ f : ℕ → ℤ, ∀ i : Fin n,
      fallingColumn (k i) r = ∑ j ∈ range r, f j*fallingColumn (k i) j := by
  let v : Fin r → ℕ := fun i => if h : i.val<n then k ⟨i.val,h⟩ else 0
  obtain ⟨f,hf,e⟩ := monic_falling v
  refine ⟨fun t => -f t,fun i => ?_⟩
  have h := e (k i)
  have z : ∏ j, ((k i:ℤ)-v j) = 0 := by
    apply prod_eq_zero (mem_univ (⟨i.val,by omega⟩ : Fin r))
    simp [v,i.isLt]
  rw [z,mul_zero,sum_range_succ,hf,one_mul] at h
  simp only [neg_mul,sum_neg_distrib]
  omega

def nextColumn (k : Fin n → ℕ) (r : ℕ) (i : Fin n) : ℤ :=
  ((k i+1).choose (r+1):ℤ)

private theorem dual_dvd (k : Fin n → ℕ) (j : Fin n) (r : ℕ) :
    (pascalWindow k).det * ((j.val+1).factorial:ℤ) ∣
      ∑ i, (pascalWindow k).adjugate j i * fallingColumn (k i) r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r<n
    · let l : Fin n := ⟨r,hr⟩
      have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j l)
        (Matrix.adjugate_mul (pascalWindow k))
      simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at e
      conv_rhs =>
        arg 2
        ext i
        rw [fallingColumn,mul_left_comm]
      rw [← Finset.mul_sum]
      change _ ∣ ((r+1).factorial:ℤ) *
        ∑ i, (pascalWindow k).adjugate j i * pascalWindow k i l
      rw [e]
      by_cases eq : j=l
      · rw [ite_eq_left eq,eq,mul_one,mul_comm]
      simp [eq]
    obtain ⟨f,e⟩ := reduce_column k (le_of_not_gt hr)
    simp only [e,Finset.mul_sum]
    rw [sum_comm]
    apply dvd_sum
    intro u hu
    convert dvd_mul_of_dvd_right (ih u (mem_range.mp hu)) (f u) using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem scaled_minor (k : Fin n → ℕ) (j : Fin n) (r : ℕ) :
    (pascalWindow k).det * ((j.val+1).factorial:ℤ) ∣
      ((r+1).factorial:ℤ) * ((pascalWindow k).updateCol j (nextColumn k r)).det := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  convert dual_dvd k j r using 1
  apply sum_congr rfl
  intro i _
  unfold nextColumn fallingColumn
  ring

/-- Moving a column two steps to the right costs at most two consecutive factors. -/
theorem scaled_two (k : Fin n → ℕ) (j : Fin n) :
    (pascalWindow k).det ∣ ((j.val:ℤ)+2)*((j.val:ℤ)+3) *
      ((pascalWindow k).updateCol j (nextColumn k (j.val+2))).det := by
  have d := scaled_minor k j (j.val+2)
  rw [Nat.factorial_succ (j.val+2),Nat.factorial_succ (j.val+1)] at d
  push_cast at d
  obtain ⟨x,h⟩ := d
  refine ⟨x,?_⟩
  apply mul_right_cancel₀ (show ((j.val+1).factorial:ℤ)≠0 by positivity)
  convert h using 1 <;> ring

end WordBases.Pieces.WindowPoly
