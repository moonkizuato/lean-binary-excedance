module
public import WordBases.FoldAdvanceExamples
public import WordBases.FoldAdvanceSharp
public import WordBases.FoldAdvanceUniform

/-! A common translation on growing prefixes, two grid points for almost all lengths and a sharp square-root exception count. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem growing_advance (hr : 2 ≤ r) (a : (32*(r+2))^3 < n) :
    Switch n r (threshold n r) ∧
    |scaled n (threshold n r)+4*threshold n r-junction r| ≤
      15*((r:ℝ)+2)^2*threshold n r^2 ∧
    ((n:ℝ)-1)*(travel n r-2)^2 < 192*((r:ℝ)+2)^5 ∧
    (48*(r+2)^5 < n →
      threshold n r < sample (junction r) n ∧ Only n (sample (junction r) n) (r+1)) :=
  ⟨(cubic_switch (by omega : 0 < r) a).1,location hr a,squared hr a,sign_condition hr a⟩

theorem simultaneous_mesh (hk : 2 ≤ k) (M : ℕ) (e : 0 < M) :
    ∃ S : Finset ℕ, #S^2 ≤ 36864*(k+2)^7*M ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ M → n ∉ S → Segment n k ∧
        ∀ r : ℕ, 2 ≤ r → r ≤ k →
          (betweenSet n r).ncard=2 ∧
          (∀ j : ℕ, j ∈ betweenSet n r ↔ j=tick n r-1 ∨ j=tick n r) ∧
          (∀ j : ℕ, j ∈ betweenSet n r → Predicted n j r ∧ Only n (mesh n j) (r+1)) := by
  refine ⟨excluded k M,excluded_sq hk e,fun n a b f => ?_⟩
  obtain ⟨p,q⟩ := outside b a f
  refine ⟨cubic_segment p,fun r hr u => ?_⟩
  have h := (size_mono u).trans p
  exact ⟨two_count hr h (q r hr u),two_points hr h (q r hr u),fun _ => gap_prediction hr h⟩

theorem second_grid (e : 675000001 ≤ n) :
    (∀ j : ℕ, j ∈ betweenSet n 2 ↔
      4*j^2 < 27*(n-1) ∧ 27*(n-1) ≤ 4*(j+2)^2+65) ∧
    ((betweenSet n 2).ncard=3 ↔
      4*(tick n 2)^2 < 27*(n-1) ∧ 27*(n-1) ≤ 4*(tick n 2)^2+65) ∧
    ((betweenSet n 2).ncard=3 → nth3 (count3 n)=n) ∧
    |(count3 n:ℝ)+155000-62/27*forecast n 2| < 3 :=
  ⟨second_between e,second_three e,fun g => (inverse3 e g).2,count_estimate e⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
