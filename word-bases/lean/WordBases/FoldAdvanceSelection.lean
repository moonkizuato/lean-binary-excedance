module
public import WordBases.FoldAdvanceLocal

/-! Uniform support decisions for translated weights. At the boundary of the stated tolerance the strict error bound still decides the winning size. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem choose_sides (hr : 2 ≤ r) (e : size r ≤ n) (hu : 0 < u)
    (a : 192*((r:ℝ)+2)^5 ≤ ((n:ℝ)-1)*u^2)
    (hx : |x| ≤ 17*((r:ℝ)+2)) :
    LocalPair n r (probe n r x) ∧
    (2+u ≤ x → Only n (probe n r x) r) ∧
    (x ≤ 2-u → Only n (probe n r x) (r+1)) := by
  have v : 0 < r := by omega
  have h := probe_choice v e hx
  obtain ⟨l,b⟩ := abs_lt.mp (tolerance hr e hu a)
  obtain ⟨c,d⟩ := LocalPair.choose (size_two e) (cubic_switch v e).1 h
  exact ⟨h,fun q => c (by linarith only [b,q]),fun q => d (by linarith only [l,q])⟩

theorem sign_condition (hr : 2 ≤ r) (e : size r ≤ n)
    (a : 48*(r+2)^5 < n) :
    threshold n r < sample (junction r) n ∧ Only n (sample (junction r) n) (r+1) := by
  have d : 48*((r:ℝ)+2)^5+1 ≤ n := by exact_mod_cast a
  have l : 192*((r:ℝ)+2)^5 ≤ ((n:ℝ)-1)*2^2 := by linarith only [d]
  have b : 0 < travel n r := by
    linarith only [(abs_lt.mp (tolerance hr e (by norm_num : (0:ℝ) < 2) l)).1]
  have w := (choose_sides hr e (by norm_num) l
    (by rw [abs_zero];positivity : |(0:ℝ)| ≤ 17*((r:ℝ)+2))).2.2 (by norm_num)
  exact ⟨sub_pos.mp (pos_of_mul_pos_right b (length_pos (size_two e)).le),
    by simpa [probe] using w⟩

theorem early_prefix (hk : 2 ≤ k) (e : size k ≤ n) (a : 48*(k+2)^5 < n) :
    Segment n k ∧ ∀ r : ℕ, 0 < r → r ≤ k →
      threshold n r < sample (junction r) n ∧ Only n (sample (junction r) n) (r+1) := by
  refine ⟨cubic_segment e, fun r hr g => ?_⟩
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with v|v
  · subst r
    have hn := (size_mono hk).trans e
    norm_num [size] at hn
    refine ⟨(first_bracket (by omega : 1429155 ≤ n)).2.2.1,?_⟩
    have t := (cubic_segment e).between (by decide : 0 < 2) hk
      (sample_spec (junction_pos (by decide : 0 < 1)) (size_two e)).1
      (Or.inr (first_bracket (by omega : 1429155 ≤ n)).2.2.1)
    exact t (below (by decide) ((size_mono hk).trans e) (Or.inl (by
      rw [(sample_spec (junction_pos (by decide : 0 < 1)) (size_two e)).2]
      linarith only [junction_gap (by decide : 0 < 1)])))
  exact sign_condition v ((size_mono g).trans e)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) a)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
