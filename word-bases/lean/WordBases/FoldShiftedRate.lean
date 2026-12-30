module
public import WordBases.FoldShiftedRegime

/-! An explicit second approximation with a remainder of order one over length to the three halves. The limit is phrased with elementary quantifiers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def probe (n r : ℕ) (x : ℝ) := sample (junction r) n - x/((n:ℝ)-1)

theorem probe_eq (hn : 2 ≤ n) (r : ℕ) (x : ℝ) :
    ((n:ℝ)-1)*(probe n r x-sample (junction r) n) = -x := by
  rw [probe,sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ (length_pos hn).ne']

theorem offset_eq (hn : 2 ≤ n) (r : ℕ) (z : ℝ) :
    offset n r z = ((n:ℝ)-1)*(z-probe n r (advance r)) := by
  unfold offset probe
  rw [sub_sub_eq_add_sub,mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ (length_pos hn).ne']
  ring

theorem location_error (s : Switch n r z) (h : Fine B n z) (low : z ≤ 1/32)
    (hn : 3 ≤ n) (hr : 0 < r) :
    |z-probe n r (advance r)| ≤
      radius B r*sample (junction r) n/(junction r*((n:ℝ)-1)) := by
  have a : 2 ≤ n := by omega
  have b := corrected_offset s h low hn hr
  rw [offset_eq a,abs_mul,abs_of_pos (length_pos a)] at b
  exact (le_div_iff₀ (mul_pos (junction_pos hr) (length_pos a))).mpr (by linarith only [b])

theorem shift_rate (hr : 0 < r) (hB : junction r+2 < B) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧
      |scaled n (threshold n r)+slope r*threshold n r-junction r| ≤ control B r*threshold n r^2 ∧
      |threshold n r-probe n r (advance r)| ≤
        radius B r*sample (junction r) n/(junction r*((n:ℝ)-1)) := by
  obtain ⟨N,a,f⟩ := near_switch hr hB
  refine ⟨N,a,fun n t => ?_⟩
  obtain ⟨s,h,low⟩ := f n t
  exact ⟨s,displaced s h low (a.trans t) hr,location_error s h low (a.trans t) hr⟩

theorem advance_limit (hr : 0 < r) (hu : 0 < u) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧
      |((n:ℝ)-1)*(sample (junction r) n-threshold n r)-advance r| < u := by
  obtain ⟨B,b⟩ := exists_nat_gt (junction r+2)
  obtain ⟨N,a,f⟩ := near_switch hr b
  have p := junction_pos hr
  have v := radius_pos B r
  obtain ⟨M,_,g⟩ := sample_small p (show 0 < u*junction r/radius B r by positivity)
  refine ⟨max N M,by omega,fun n t => ?_⟩
  obtain ⟨s,h,low⟩ := f n (by omega)
  refine ⟨s,?_⟩
  rw [show ((n:ℝ)-1)*(sample (junction r) n-threshold n r)-advance r =
    -offset n r (threshold n r) by unfold offset;ring,abs_neg]
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (corrected_offset s h low (by omega) hr)
    (by linarith only [(lt_div_iff₀ v).mp (g n (by omega))])) p.le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
