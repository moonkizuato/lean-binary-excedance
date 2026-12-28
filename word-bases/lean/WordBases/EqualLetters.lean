module
public import WordBases.BinomialVolume

/-! The single-zero catalogue of an equal-weight window, at every offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Finset Polynomial
variable {m n h k t j : ℕ}

/-- The case k=0 uses a silent leading zero. -/
def letter (k t : ℕ) := appendOnes (2*(2^k-1)) t

theorem letter_weight (k t : ℕ) : wt (letter k t)=k+t := by
  rw [letter,wt_append,wt_even,wt_mersenne]

theorem letter_trail (k t : ℕ) : Runs.trail (letter k t)=t := Runs.trail_at _ _

theorem letter_small (k t : ℕ) : letter k t < 2^(wt (letter k t)+1) := by
  rw [letter_weight,letter,appendOnes,show k+t+1=t+(k+1) by omega,pow_add]
  have e : 2*(2^k-1)+1 ≤ 2^(k+1) := by rw [pow_succ];have := Nat.two_pow_pos k;omega
  have a := Nat.mul_le_mul_left (2^t) e
  have b : 0<2^t*(2*(2^k-1)+1) := by positivity
  omega

theorem small_letter {x : ℕ} (p : x<2^(wt x+1)) :
    ∃ k ≤ wt x, x=letter k (wt x-k) := by
  obtain ⟨a,e⟩ := Runs.unpack x
  have w : wt x = wt a + Runs.trail x := by
    conv_lhs => rw [e,wt_append,wt_even]
  have a0 : 0 < 2^Runs.trail x*(2*a+1) := by positivity
  have lo : a < 2^wt a := by
    have g : 2^Runs.trail x*(2*a+1) ≤ 2^Runs.trail x*2^(wt a+1) := by
      rw [← pow_add,show Runs.trail x+(wt a+1)=wt x+1 by omega]
      unfold appendOnes at e
      omega
    have b := Nat.le_of_mul_le_mul_left g (Nat.two_pow_pos _)
    rw [pow_succ] at b
    omega
  have r := (weight_ceiling lo).2 rfl
  refine ⟨wt a,by omega,?_⟩
  rw [letter,show wt x-wt a=Runs.trail x by omega,show 2^wt a-1=a by omega]
  exact e

private theorem r_tail (a t : ℕ) : R (appendOnes a t)=X^t*R a := by
  induction t generalizing a with
  | zero => simp [appendOnes]
  | succ t ih => rw [append_succ,ih,R_odd,pow_succ,mul_assoc]

theorem letter_coeff (k t j : ℕ) (lo : j≤k+t) :
    (R (letter k t)).coeff (k+t-j+1) = ((k+1).choose (j+1):ℤ) := by
  rw [letter,r_tail,R_even,R_ones,coeff_X_pow_mul']
  by_cases e : j≤k
  · rw [ite_eq_left (by omega),show k+t-j+1-t=(k+1-(j+1))+1 by omega,delta_monomial,
      RowPoly.kernel,ite_eq_left (by omega),Nat.choose_symm (by omega)]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  split
  · rw [show k+t-j+1-t=0 by omega,delta_monomial,kernel_right_zero]
  rfl

/-- Every equal-weight solution consists of these n explicit words. -/
theorem equal_codes (W : Fin n → ℕ) (d : (Tiles.diagonal m W).det ^ 2=1)
    (w : ∀ i, wt (W i)+1=m+n) (small : ∀ i, W i<2^(wt (W i)+1)) :
    codes W = codes (fun i : Fin n => letter i.val (m+n-1-i.val)) := by
  choose k hk form using fun i => small_letter (small i)
  have bound (i : Fin n) : wt (W i)<m+n := by have := w i;omega
  have eq : pascalWindow k = (ordinary m W).submatrix id Fin.revPerm := by
    ext i j
    simp only [pascalWindow,ordinary,Matrix.submatrix_apply,Fin.revPerm_apply,
      Matrix.of_apply,id_eq,Fin.val_rev]
    have t := hk i
    have u := w i
    have v := j.isLt
    conv_rhs => rw [form i]
    rw [show m+(n-(j.val+1))+1=k i+(wt (W i)-k i)-j.val+1 by omega,
      letter_coeff _ _ _ (by omega)]
  have e : (pascalWindow k).det^2=1 := by
    rw [eq,Matrix.det_permute',mul_pow,same_det m W bound,d]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=n))) with u|u <;>
      rw [u] <;> simp
  obtain ⟨σ,nodes⟩ := pascal_labels k e
  rw [← Large.codes_permuted W σ]
  apply congrArg codes
  funext i
  change W (σ i)=_
  have wt_eq := w (σ i)
  exact (form (σ i)).trans (by rw [nodes,show wt (W (σ i))=m+n-1 by omega])

end WordBases.Pieces.WindowPoly
