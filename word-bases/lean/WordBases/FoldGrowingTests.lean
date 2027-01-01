module
public import WordBases.FoldGrowingRate

/-! One-sided comparisons at a queried weight. The upper weight is unrestricted, even outside the dilute window. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem below (hr : 0 < r) (e : size r ≤ n)
    (a : scaled n z+1/2 ≤ junction r ∨
      scaled n z+51*((r:ℝ)+2)*z < junction r) : z < threshold n r := by
  obtain ⟨s₀,_,q₀,u₀⟩ := cubic_switch hr e
  have d := (abs_le.mp q₀).1
  by_contra! bad
  have f : scaled n (threshold n r) ≤ scaled n z := by
    rcases lt_or_eq_of_le bad with v|v
    · exact (scaled_mono (size_two e) s₀.pos v).le
    rw [v]
  have v₀ := mul_le_mul_of_nonneg_left bad (show 0 ≤ 51*((r:ℝ)+2) by positivity)
  rcases a with m₀|m₀ <;> linarith only [m₀,v₀,d,f,u₀]

theorem above (hr : 0 < r) (e : size r ≤ n) (hz : 0 < z)
    (a : junction r+1/2 ≤ scaled n z ∨
      junction r+51*((r:ℝ)+2)*z < scaled n z) : threshold n r < z := by
  obtain ⟨s₀,_,q₀,u₀⟩ := cubic_switch hr e
  have d := (abs_le.mp q₀).2
  by_contra! bad
  rcases a with m₀|m₀
  · have f : scaled n z ≤ scaled n (threshold n r) := by
      rcases lt_or_eq_of_le bad with v|v
      · exact (scaled_mono (size_two e) hz v).le
      rw [v]
    linarith only [m₀,f,d,u₀]
  have h := size_two e
  have h₀ : (2:ℝ) ≤ n := by exact_mod_cast h
  have g : 51*((r:ℝ)+2) < ((n:ℝ)-1)*z := by
    apply lt_of_mul_lt_mul_right _ hz.le
    unfold scaled at m₀
    linarith only [junction_pos hr,m₀]
  have b₀ : 0 ≤ ((n:ℝ)-1)*(threshold n r+z)-51*((r:ℝ)+2) := by
    linarith only [g,mul_pos (show 0 < (n:ℝ)-1 by linarith only [h₀]) s₀.pos]
  unfold scaled at m₀ d
  linarith only [m₀,d,mul_nonneg (sub_nonneg.mpr bad) b₀]

theorem count_at (hr : 0 < r) (e : size r ≤ n) (hz : 0 < z)
    (l₀ : r=1 ∨ junction (r-1)+1/2 ≤ scaled n z ∨
      junction (r-1)+51*((r:ℝ)+1)*z < scaled n z)
    (u₀ : scaled n z+1/2 ≤ junction r ∨
      scaled n z+51*((r:ℝ)+2)*z < junction r) : Only n z r := by
  apply (cubic_segment e).between hr le_rfl hz _ (below hr e u₀)
  rcases l₀ with h|h
  · exact Or.inl h
  by_cases h₁ : r=1
  · exact Or.inl h₁
  right
  apply above (by omega : 0 < r-1) ((size_mono (by omega)).trans e) hz
  rwa [Nat.cast_sub hr,Nat.cast_one,show (r:ℝ)-1+2=r+1 by ring]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
