module
public import WordBases.FoldGrowingUniform

/-! A fixed interval of scaled weights for each new winning rank, including the rank just after the certified prefix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem long_gap (hr : 0 < r) : junction r+5/4 < junction (r+1) := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with h|h
  · subst r
    rw [junction_two,junction_one]
    obtain ⟨_,q₀⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3)
    nlinarith only [q₀]
  linarith only [junction_step h]

theorem plateau (hr : 0 < r) (e : size r ≤ n) (hz : 0 < z)
    (a : junction r+1/2 ≤ scaled n z) (b₀ : scaled n z ≤ junction r+3/4) :
    Only n z (r+1) := by
  have h := length_span e
  have s₀ := span_large hr
  have l : scaled n z+1 ≤ span r := by
    unfold span
    linarith only [b₀,junction_high hr]
  obtain ⟨p,q₀⟩ := small_weight s₀ h hz l
  exact p.isolate (size_two e) (by omega) s₀ (span_bound hr le_rfl).2 q₀
    (Or.inr (by simpa using a)) (by linarith only [b₀,long_gap hr])

theorem right_sample (hr : 0 < r) (e : size r ≤ n) :
    Only n (sample (junction r+1/2) n) (r+1) := by
  obtain ⟨p,q₀⟩ := sample_spec (show 0 < junction r+1/2 by
    linarith only [junction_pos hr]) (size_two e)
  exact plateau hr e p q₀.ge (by linarith only [q₀])

theorem ranks_realized (hk : 0 < k) (e : size k ≤ n) (hr : 0 < r) (a : r ≤ k+1) :
    ∃ z : ℝ, 0 < z ∧ Only n z r := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with h|h
  · subst r
    have p := (cubic_segment e).2 1 (by decide) hk
    refine ⟨threshold n 1/2,half_pos p.pos,?_⟩
    exact (cubic_segment e).between (by decide) hk (half_pos p.pos) (Or.inl rfl)
      (half_lt_self p.pos)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have v : 0 < m := by omega
  have w₀ : 0 < junction m+1/2 := by linarith only [junction_pos v]
  exact ⟨_,(sample_spec w₀ (size_two e)).1,right_sample v ((size_mono (by omega)).trans e)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
