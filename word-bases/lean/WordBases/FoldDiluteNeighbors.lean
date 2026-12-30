module
public import WordBases.FoldDiluteBreaks

/-! Exact comparison of two consecutive candidate powers. A separate quadratic handles the exceptional first branch. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem initial_identity (x : ℝ) :
    branch x 2-branch x 1 = (x+junction 1-4)/4*(x-junction 1) := by
  rw [first,later _ (le_refl 2),term,junction_one]
  obtain ⟨_,e⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ)<3)
  push_cast
  linarith only [e]

theorem power_identity (hr : 2 ≤ r) (x : ℝ) :
    branch x (r+1)-branch x r = x^r/((↑(r+1:ℕ):ℝ)^(r+1))*(x-junction r) := by
  rw [later _ (by omega : 2 ≤ r+1),later _ hr,junction_formula hr,term,term,div_pow,div_pow]
  have : 0 < r := by omega
  rw [pow_succ x]
  field_simp

theorem junction_sign (hx : 0 < x) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ branch x (r+1)-branch x r=a*(x-junction r) := by
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with e|e
  · subst r
    exact ⟨_,by linarith only [hx,small_junction.1],initial_identity x⟩
  exact ⟨_,by positivity,power_identity e x⟩

theorem better_left (hx : 0 < x) (hr : 0 < r) (e : x < junction r) :
    branch x (r+1) < branch x r := by
  obtain ⟨a,p,f⟩ := junction_sign hx hr
  exact sub_neg.mp (f.trans_lt (mul_neg_of_pos_of_neg p (sub_neg.mpr e)))

theorem better_right (hx : 0 < x) (hr : 0 < r) (e : junction r < x) :
    branch x r < branch x (r+1) := by
  obtain ⟨a,p,f⟩ := junction_sign hx hr
  exact sub_pos.mp (f.symm ▸ mul_pos p (sub_pos.mpr e))

theorem neighboring_tie (hx : 0 < x) (hr : 0 < r) :
    branch x (r+1) = branch x r ↔ x = junction r := by
  obtain ⟨a,p,f⟩ := junction_sign hx hr
  rw [← sub_eq_zero,f,mul_eq_zero,or_iff_right p.ne',sub_eq_zero]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
