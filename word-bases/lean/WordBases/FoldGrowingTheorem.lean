module
public import WordBases.FoldGrowingPlateau
public import WordBases.FoldGrowingTrillion
public import WordBases.FoldGrowingEnvelope

/-! A cubic sufficient length for an ordered prefix, uniform error and open support plateaux. The bound does not claim the largest such prefix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem growing_prefix (hk : 0 < k) (e : (32*(k+2))^3 < n) :
    Segment n k ∧
    (∀ r : ℕ, 0 < r → r ≤ k →
      Switch n r (threshold n r) ∧
      |scaled n (threshold n r)-junction r| < 1/2 ∧
      ((n:ℝ)-1)*|threshold n r-sample (junction r) n| < 51*((r:ℝ)+2) ∧
      ∀ z : ℝ, 0 < z → junction r+1/2 ≤ scaled n z →
        scaled n z ≤ junction r+3/4 → Only n z (r+1)) ∧
    ∀ r : ℕ, 0 < r → r ≤ k+1 → ∃ z : ℝ, 0 < z ∧ Only n z r := by
  have s : size k ≤ n := e
  refine ⟨cubic_segment s,fun r hr a => ?_,fun _ hr a => ranks_realized hk s hr a⟩
  have h := (size_mono a).trans s
  exact ⟨(cubic_switch hr h).1,cubic_location hr h,cubic_rate hr h,fun _ => plateau hr h⟩

theorem from_length (hn : 2 ≤ n) :
    Segment n (icbrt (n-1)/32-2) ∧
    (∀ k : ℕ, 0 < k → (k ≤ icbrt (n-1)/32-2 ↔ (32*(k+2))^3 < n)) ∧
    ∀ r : ℕ, 0 < r → r ≤ icbrt (n-1)/32-2 →
      ((n:ℝ)-1)*(scaled n (threshold n r)-junction r)^2 < 7803*((r:ℝ)+2)^3 :=
  ⟨guaranteed_segment hn,fun _ h => guaranteed_iff h,
    fun _ h l₀ => squared_error h ((guaranteed_iff h).mp l₀)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
