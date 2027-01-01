module
public import WordBases.FoldAdvanceDensity
public import WordBases.FoldAdvanceLimits

/-! Every point strictly inside an early gap has genuinely different nominal and actual winning ranks. No separation hypothesis is needed here. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem gap_support (hr : 2 ≤ r) (e : size r ≤ n) (a : threshold n r < z)
    (b : z < sample (junction r) n) :
    Only n z (r+1) ∧ ∀ k : ℕ, 0 < k → k ≠ r →
      branch (scaled n z) k < branch (scaled n z) r := by
  have h : 0 < r := by omega
  have hn := size_two e
  have s₀ := (cubic_switch h e).1
  have hz := s₀.pos.trans a
  have u := (scaled_mono hn hz b).trans_eq (sample_spec (junction_pos h) hn).2
  have l := scaled_mono hn s₀.pos a
  have d : -(1/2) < scaled n z-junction r := by
    linarith only [l,(abs_lt.mp (cubic_location h e)).1]
  have x : 0 < scaled n z := by linarith only [d,junction_min h]
  have p := localization h e hz (abs_le.mpr ⟨d.le,by linarith only [u]⟩)
  constructor
  · intro ls g f
    have t := s₀.after _ a ls g f
    have := p.2 ls g f
    omega
  intro k hk q
  rcases lt_or_gt_of_ne q with v|v
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact climb x hk (by linarith only [d,junction_gap (by omega : 0 < m)]) (by omega)
  exact decline x h u v

theorem gap_prediction (hr : 2 ≤ r) (e : size r ≤ n) (a : j ∈ betweenSet n r) :
    Predicted n j r ∧ Only n (mesh n j) (r+1) := by
  have h := gap_support hr e a.1 a.2
  exact ⟨h.2,h.1⟩

theorem two_count (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    (betweenSet n r).ncard=2 := by
  have h := tick_large hr e
  apply Set.ncard_eq_two.mpr
  refine ⟨tick n r-1,tick n r,by omega,?_⟩
  ext j
  exact two_points hr e f j

theorem second_difference (e : 675000001 ≤ n) (a : j ∈ betweenSet n 2) :
    Predicted n j 2 ∧ Only n (mesh n j) 3 :=
  gap_prediction (by decide) (large_second e) a

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
