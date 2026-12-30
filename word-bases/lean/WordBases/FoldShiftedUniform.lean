module
public import WordBases.FoldShiftedProfile

/-! A finite maximum of explicit elementary functions approximates the normalized mass uniformly to second order. This includes ties and arbitrarily small scaled lengths. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def totalError (B : ℕ) := ∑ r ∈ range (B+1), error B r

theorem within_total (e : r ≤ B) : error B r ≤ totalError B :=
  single_le_sum (f:=error B) (fun k _ => (error_pos B k).le) (mem_range.mpr (Nat.lt_succ_of_le e))

theorem totalError_pos (B : ℕ) : 0 < totalError B :=
  (error_pos B 0).trans_le (within_total (Nat.zero_le _))

theorem compare_candidate (h : Fine B n z) (low : z ≤ 1/32) (hn : 2 ≤ n) (r : ℕ) :
    candidate (scaled n z) z r ≤ peak z n/z^2 + totalError B*z^2 := by
  have a := end_floor h.pos hn
  have t := mul_nonneg (totalError_pos B).le (sq_nonneg z)
  unfold candidate
  split
  next hr =>
    rcases le_or_gt (r:ℝ) (scaled n z) with e|e
    · have g : r ≤ B := by exact_mod_cast (e.trans (scaled_size h.toRegime))
      have u : errorLower B r ≤ error B r := le_add_of_nonneg_right (errorUpper_pos ..).le
      exact (lower_bound h.toRegime hn hr e).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (u.trans (within_total g)) (sq_nonneg z)))
    have b := scaled_nonneg (by omega : 1 ≤ n) z
    exact (short_power h.pos low b e.le).trans (by linarith only [a,t,b])
  exact a.trans (le_add_of_nonneg_right t)

theorem winning_candidate (h : Fine B n z) (low : z ≤ 1/32) (hn : 3 ≤ n)
    (w : Wins n z r) :
    peak z n/z^2 ≤ candidate (scaled n z) z r + totalError B*z^2 := by
  have a : 2 ≤ n := by omega
  have t := mul_nonneg (totalError_pos B).le (sq_nonneg z)
  unfold candidate
  split
  next hr =>
    have e : r ≤ B := by
      obtain ⟨ls,g,f,d⟩ := w
      exact index_bound h.toSmall a g f d hr
    have u := (abs_le.mp (corrected h low hn hr w)).2
    rw [later _ hr] at u
    linarith only [u,mul_le_mul_of_nonneg_right (within_total e) (sq_nonneg z)]
  next hr =>
    obtain ⟨ls,g,f,d⟩ := w
    have b := (SparseEnds.sparse h.pos a g (by omega)).1
    rw [f,ends_mass z a] at b
    rw [div_le_iff₀ (pow_pos h.pos 2)]
    unfold side at b
    unfold scaled
    linarith only [b,mul_nonneg t (sq_nonneg z)]

theorem uniform_profile (h : Fine B n z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    |peak z n/z^2-profile B (scaled n z) z| ≤ totalError B*z^2 := by
  obtain ⟨r,_,e⟩ := profile_attained B (scaled n z) z
  obtain ⟨ls,g,f⟩ := (peak_spec h.pos n).2.2
  obtain ⟨k,_,d,_⟩ := active h.toRegime (by omega) g f
  have u := winning_candidate h low hn (r:=k) ⟨ls,g,f,d⟩
  have v := whole_profile h.pos low (scaled_nonneg (by omega : 1 ≤ n) z) (scaled_size h.toRegime) k
  exact abs_le.mpr ⟨by linarith only [e,compare_candidate h low (by omega) r],
    by linarith only [u,v]⟩

theorem support_test (h : Fine B n z) (low : z ≤ 1/32) (hn : 3 ≤ n) (w : Wins n z r) :
    profile B (scaled n z) z - candidate (scaled n z) z r ≤ 2*totalError B*z^2 := by
  linarith only [(abs_le.mp (uniform_profile h low hn)).1,winning_candidate h low hn w]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
