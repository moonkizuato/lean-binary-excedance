module
public import WordBases.FoldQuartetSeries

/-! Both normalized coefficients converge. These limits include the first-crossing coefficient previously derived in the paper. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def TwoLimits (r : ℕ) (f : ℕ → ℝ) (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    |f n/refWt n r-x| < ε ∧ |(f n-x*refWt n r)/refWt n r^2-y| < ε

theorem limit_step (p : 0 < z) (q : z < 1) (v : |y| ≤ 3)
    (a : |u-(x*z+y*z^2)| ≤ 20*z^3) :
    |u/z-x| ≤ 23*z ∧ |(u-x*z)/z^2-y| ≤ 20*z := by
  have subeq (a b c : ℝ) (e : b ≠ 0) : a/b-c=(a-c*b)/b := by
    rw [sub_div,mul_div_cancel_right₀ _ e]
  constructor
  · rw [subeq _ _ _ p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
    have t := abs_le.mp a
    have r := abs_le.mp v
    apply abs_le.mpr
    constructor <;> linarith only [t,mul_le_mul_of_nonneg_right r.1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right r.2 (sq_nonneg z),mul_le_mul_of_nonneg_right q.le (sq_nonneg z)]
  rw [subeq _ _ _ (pow_pos p 2).ne',abs_div,abs_of_pos (pow_pos p 2),
    div_le_iff₀ (pow_pos p 2)]
  rw [sub_sub,show 20*z*z^2=20*z^3 by ring]
  exact a

theorem two_limits {f : ℕ → ℝ} (hr : 0 < r) (v : |y| ≤ 3)
    (a : ∀ n : ℕ, k ≤ n → |f n-(x*refWt n r+y*refWt n r^2)| ≤ 20*refWt n r^3) :
    TwoLimits r f x y := by
  intro ε p
  obtain ⟨N,hN,b⟩ := sample_small (junction_pos hr) (show 0 < min 1 (ε/23) by positivity)
  refine ⟨max N k,hN.trans (le_max_left ..),fun n g => ?_⟩
  obtain ⟨h,u⟩ := max_le_iff.mp g
  obtain ⟨j,t⟩ := lt_min_iff.mp (b n h)
  have q : 0 < refWt n r := (sample_spec (junction_pos hr) (hN.trans h)).1
  have l : refWt n r < ε/23 := t
  obtain ⟨d,e⟩ := limit_step q j v (a n u)
  exact ⟨d.trans_lt (by linarith only [l]),e.trans_lt (by linarith only [q,l])⟩

theorem first_limits : TwoLimits 1 (fun n => advance 1-travel n 1) alpha beta := by
  apply two_limits (k:=1429155) (by decide) _ (fun _ => first_series)
  unfold beta
  exact abs_le.mpr (by constructor <;> linarith only [rad_interval])

theorem second_limits : TwoLimits 2 (fun n => travel n 2-2) (11/9) (-(1520/729)) := by
  apply two_limits (k:=startN) (by decide) (by norm_num)
  intro n h
  rw [show travel n 2-2-(11/9*refWt n 2+ -(1520/729)*refWt n 2^2) =
      travel n 2-(2+11/9*refWt n 2-1520/729*refWt n 2^2) by ring]
  exact second_series h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
