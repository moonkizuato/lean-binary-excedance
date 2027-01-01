module
public import WordBases.FoldAdvanceFlat

/-! The error in the count stays in an explicit bounded interval including the first admissible length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem tight_upper (e : 675000001 ≤ n) (g : tick n 2=m) : discrepancy n ≤ 80 := by
  have t := tick_min e
  have a : (count3 n:ℝ) ≤ fullCount (m+1) := by exact_mod_cast (count_range e g).2
  have b := (residual_bounds (by omega : 67500 ≤ m+1)).2
  rw [residual3,Nat.cast_succ] at b
  unfold discrepancy
  linarith only [b,a,(prediction_cell e g).1]

theorem tight_lower (e : 675000001 ≤ n) (g : tick n 2=m) : -26 ≤ discrepancy n := by
  have t := tick_min e
  have h : 67500 ≤ m := by omega
  obtain ⟨_,b⟩ := prediction_cell e g
  have l := (residual_bounds h).1
  have v := (residual_bounds (by omega : 67500 ≤ m+1)).1
  rw [residual3,Nat.cast_succ] at v
  rw [residual3] at l
  unfold discrepancy
  by_cases r : endBlock m ≤ n
  · have d : (fullCount (m+1):ℝ) ≤ count3 n := by
      exact_mod_cast ((end_value h).ge.trans (count3_mono r))
    linarith only [b,v,d]
  rcases le_or_gt n (beginCell m) with q|q
  · have k : (level n:ℝ) ≤ 4*(m:ℝ)^2 := by
      have d : level n ≤ 4*m^2 := by unfold level;unfold beginCell at q;omega
      exact_mod_cast d
    rw [prediction_level (by omega)] at k
    have y : forecast n 2 ≤ (m:ℝ) := by
      by_contra! bad
      linarith only [k,pow_lt_pow_left₀ bad (Nat.cast_nonneg _) (by decide : 2 ≠ 0)]
    have s : (fullCount m:ℝ) ≤ count3 n := by exact_mod_cast (count_range e g).1
    linarith only [l,s,y]
  have c : shortBlock m n := block_iff.mpr ⟨q,le_of_not_ge r⟩
  have s : (fullCount m:ℝ)+1 ≤ count3 n := by
    have d : fullCount m+1 ≤ count3 n := by rw [count_in_block h c];omega
    exact_mod_cast d
  have w : (level n:ℝ) ≤ 4*(m:ℝ)^2+65 := by exact_mod_cast c.2
  rw [prediction_level (by omega)] at w
  have d : forecast n 2 < (m:ℝ)+1/4 := by
    by_contra! bad
    have y : (67500:ℝ) ≤ m := by exact_mod_cast h
    linarith only [y,w,pow_le_pow_left₀ (by positivity) bad 2]
  linarith only [l,s,d]

theorem count_error (e : 675000001 ≤ n) :
    -26 ≤ discrepancy n ∧ discrepancy n ≤ 80 := ⟨tight_lower e rfl,tight_upper e rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
