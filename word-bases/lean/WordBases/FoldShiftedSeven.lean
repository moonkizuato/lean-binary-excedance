module
public import WordBases.FoldShiftedFour

/-! An explicit two-sided example for the common translation. Sufficient lengths are conservative and come from exact integer comparisons. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def precisionN : ℕ := 7*10^150+1

theorem seven_test (hn : precisionN ≤ n) (h : Small 7 n z) : Fine 7 n z := by
  have a : 7*(10:ℝ)^150+1 ≤ n := by exact_mod_cast hn
  have b : z < 1/10^75 := by
    by_contra! bad
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^75) bad 2
    have w := mul_lt_mul_of_pos_right (show 7*(10:ℝ)^150 < n by linarith)
      (pow_pos h.pos 2)
    have p := mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 7*10^150)
    have q := h.size
    push_cast at q
    linarith only [w,p,q]
  refine ⟨h,?_,?_⟩ <;>
    norm_num [reserve,budget,ceiling] <;> linarith only [b]

theorem seven_radius : radius 7 2 < 10^15 * junction 2 := by
  norm_num [radius,control,laterCost,factor,error,errorLower,errorUpper,fee,
    ceiling,advance,slope,junction_two]

theorem precision (hn : precisionN ≤ n) :
    |travel n 2-2| < 1/10^60 := by
  have h : secondN ≤ n := le_trans (by decide : secondN ≤ precisionN) hn
  obtain ⟨a,s,t,_,l⟩ := second_data h
  have p := junction_pos (by decide : 0 < 2)
  obtain ⟨v,e⟩ := sample_spec p (by omega : 2 ≤ n)
  have b : sample (junction 2) n < 1/10^75 := by
    have k : 7*(10:ℝ)^150+1 ≤ n := by exact_mod_cast hn
    by_contra! bad
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^75) bad 2
    have j := mul_le_mul (show 7*(10:ℝ)^150 ≤ n-1 by linarith) w (by norm_num) (by linarith)
    unfold scaled at e
    linarith only [e,j,junction_two]
  have c := corrected_offset s (seven_test hn t) (by linarith) a (by decide)
  have d : travel n 2-2= -offset n 2 (threshold n 2) := by
    rw [travel,offset,show advance 2=2 by norm_num [advance,slope]]
    ring
  rw [d,abs_neg]
  apply lt_of_mul_lt_mul_right _ p.le
  exact c.trans_lt (by
    linarith only [mul_lt_mul_of_pos_right seven_radius v,mul_lt_mul_of_pos_left b p])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
