module
public import WordBases.FoldShiftedDisplacement

/-! Completing a square transfers the scaled bound to an interval in the original weight. The radius in the translated coordinate vanishes at the square root rate. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def advance (r : ℕ) := slope r/2

theorem advance_pos (r : ℕ) : 0 < advance r := half_pos (slope_pos r)

def radius (B r : ℕ) := control B r * B + advance r^2

theorem radius_pos (B r : ℕ) : 0 < radius B r :=
  add_pos_of_nonneg_of_pos (mul_nonneg (control_pos ..).le (Nat.cast_nonneg _))
    (pow_pos (advance_pos r) _)

def offset (n r : ℕ) (z : ℝ) := ((n:ℝ)-1)*(z-sample (junction r) n)+advance r

theorem length_pos (hn : 2 ≤ n) : 0 < (n:ℝ)-1 := by
  have t : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem completed (hn : 2 ≤ n) (hr : 0 < r) (z : ℝ) :
    offset n r z * (((n:ℝ)-1)*(z+sample (junction r) n)+advance r) =
      ((n:ℝ)-1)*(scaled n z+slope r*z-junction r)+advance r^2 := by
  have e := (sample_spec (junction_pos hr) hn).2
  unfold offset advance scaled
  unfold scaled at e
  linarith only [congrArg (fun x => ((n:ℝ)-1)*x) e]

theorem corrected_offset (s : Switch n r z) (h : Fine B n z) (low : z ≤ 1/32)
    (hn : 3 ≤ n) (hr : 0 < r) :
    |offset n r z| * junction r ≤ radius B r * sample (junction r) n := by
  have hn₂ : 2 ≤ n := by omega
  have p := length_pos hn₂
  have u := advance_pos r
  have v := s.pos
  obtain ⟨a,b⟩ := sample_spec (junction_pos hr) hn₂
  have c := mul_le_mul_of_nonneg_left (displaced s h low hn hr) p.le
  have d := mul_le_mul_of_nonneg_left (scaled_size h.toRegime) (control_pos B r).le
  unfold scaled at d b
  let w := ((n:ℝ)-1)*(z+sample (junction r) n)+advance r
  have l : ((n:ℝ)-1)*sample (junction r) n < w := by
    unfold w
    linarith only [mul_pos p v,u]
  have g : |offset n r z| * w ≤ radius B r := by
    have e := completed hn₂ hr z
    change offset n r z*w=_ at e
    rw [← abs_of_pos ((mul_pos p a).trans l),← abs_mul,e,radius]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (sq_nonneg (advance r)),abs_mul,abs_of_pos p]
    linarith only [c,d]
  calc
    _ = |offset n r z| * (((n:ℝ)-1)*sample (junction r) n) * sample (junction r) n := by
      linarith only [congrArg (fun x => |offset n r z| * x) b]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left l.le (abs_nonneg _)).trans g) a.le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
