module
public import WordBases.FoldMixtureHalf

/-! The unit correction misses the true count by at most two. The five limiting frequencies are symmetric, including for arbitrary rounding at half ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def errorRate (f : ℕ → ℤ) (M : ℕ) (w : ℤ) :=
  (↑(#((Ioc 675000000 M).filter fun n => (count3 n:ℤ)-f n=w)):ℝ)/sampleSize M

theorem success_mirror (z : ℝ) : success z=success (2-z) := by
  have l := mirror (27*z-27/2)
  have r := mirror (27*z-27/2+27)
  rw [show 54-(27*z-27/2)=27*(2-z)-27/2+27 by ring] at l
  rw [show 54-(27*z-27/2+27)=27*(2-z)-27/2 by ring] at r
  unfold success window
  linarith only [l,r]

theorem five_values :
    success (-1)=53/3348 ∧ success 0=901/3348 ∧ success 1=1440/3348 ∧
      success 2=901/3348 ∧ success 3=53/3348 := by
  obtain ⟨a,b⟩ := lower_values
  have l : success (-1)=53/3348 := by
    rw [success,window,law_zero (by norm_num : 27*(-1:ℝ)-27/2 ≤ -26),
      show 27*(-1:ℝ)-27/2+27= -27/2 by ring,a,sub_zero]
  have r : success 0=901/3348 := by
    rw [success,window,mul_zero,zero_sub,show -(27/2:ℝ)+27=27/2 by ring,b]
    linarith only [a]
  exact ⟨l,r,by rw [unit_shift];norm_num,
    by rw [success_mirror,show (2:ℝ)-2=0 by norm_num,r],
    by rw [success_mirror,show (2:ℝ)-3= -1 by norm_num,l]⟩

theorem signed_errors (q : Near (fun _ => 1) pred) (h : 675000001 ≤ n) :
    -2 ≤ (count3 n:ℤ)-pred n ∧ (count3 n:ℤ)-pred n ≤ 2 := by
  have a := abs_le.mp (q n h)
  have b := count_error h
  rw [trend_error] at b
  have u : (count3 n:ℝ) < (pred n:ℝ)+3 := by linarith only [a,b]
  have v : (pred n:ℝ) < (count3 n:ℝ)+3 := by linarith only [a,b]
  have l : (count3 n:ℤ) < pred n+3 := by exact_mod_cast u
  have r : pred n < (count3 n:ℤ)+3 := by exact_mod_cast v
  omega

theorem error_eq (f : ℕ → ℤ) (M : ℕ) (w : ℤ) :
    errorRate f M w=fraction (fun n => f n+w) M := by
  have a : ((Ioc 675000000 M).filter fun n => (count3 n:ℤ)-f n=w) =
      correctSet (fun n => f n+w) 675000000 M := by
    ext n
    rw [mem_filter,mem_Ioc,mem_correct]
    omega
  rw [errorRate,a,fraction,hits]

theorem error_bound (q : Near (fun _ => 1) pred) (h : 1350000000 ≤ M) (w : ℤ) :
    (M:ℝ)*(errorRate pred M w-success (1+w))^2 < 25600 := by
  rw [error_eq]
  exact fraction_error h (shift_rule q w)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
