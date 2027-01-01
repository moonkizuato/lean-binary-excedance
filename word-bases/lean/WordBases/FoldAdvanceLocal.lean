module
public import WordBases.FoldAdvanceRate

/-! Even at the last guaranteed transition the neighboring support sizes are the only possibilities in a closed interval around the junction. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem localization (hr : 0 < r) (e : size r ≤ n) (hz : 0 < z)
    (a : |scaled n z-junction r| ≤ 1/2) : LocalPair n r z := by
  have hn := size_two e
  have hC := span_large hr
  obtain ⟨j,h⟩ := span_bound hr le_rfl
  obtain ⟨v,w⟩ := abs_le.mp a
  have c : scaled n z+1 ≤ span r := by linarith only [j,w]
  have q : scaled n z ≤ span r := by linarith only [c]
  obtain ⟨p,u₀⟩ := small_weight hC (length_span e) hz c
  refine ⟨hz,fun ls f g => ?_⟩
  have m₀ := winner_min hz hn f g
  let k := occupied ls-1
  have y : occupied ls=k+1 := by unfold k; omega
  have w₀ : Wins n z k := ⟨ls,f,g,y⟩
  have B : k ≤ r+1 := by
    by_contra! bad
    have t := (p.pair_test hn w₀ (show 0 < r+1 by omega) hC q h).2 bad
    linarith only [w,t,u₀,junction_gap hr]
  have A : r ≤ k := by
    by_contra! bad
    have v₀ : 0 < r-1 := by omega
    have b₀ := (junction_mono v₀ (by omega : r-1 < r)).le.trans
      (show junction r ≤ span r by linarith only [j])
    have t := (p.pair_test hn w₀ v₀ hC q b₀).1 (by omega)
    linarith only [v,t,u₀,(lower_gap hr).resolve_left (by omega)]
  omega

theorem probe_choice (hr : 0 < r) (e : size r ≤ n)
    (hx : |x| ≤ 17*((r:ℝ)+2)) : LocalPair n r (probe n r x) := by
  have hn := size_two e
  obtain ⟨v,w⟩ := sample_spec (junction_pos hr) hn
  have t := (small_weight (span_large hr) (length_span e) v
    (by rw [w]; linarith only [(span_bound hr le_rfl).1])).2
  unfold span at t
  have u : 17*((r:ℝ)+2)*sample (junction r) n < junction r := by
    linarith only [t,junction_min hr]
  exact localization hr e (probe_range hn hr hx u).1
    ((probe_scaled hn hr hx u).trans (by linarith only [t]))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
