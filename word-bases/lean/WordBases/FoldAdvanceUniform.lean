module
public import WordBases.FoldAdvanceSelection

/-! Uniform convergence over arbitrary integer prefixes whose fifth powers are little-o of the length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def Slow (K : ℕ → ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ((K n:ℝ)+2)^5 < n*t

theorem slow_size (a : ((k:ℝ)+2)^5 < n*(1/32768:ℝ)) : size k ≤ n := by
  have q : ((k:ℝ)+2)^3 ≤ ((k:ℝ)+2)^5 :=
    pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) k]) (by decide)
  have v : (32*((k:ℝ)+2))^3 < n := by linarith only [a,q]
  exact (show (32*(k+2))^3 < n by exact_mod_cast v)

theorem slow_control {K : ℕ → ℕ} (g : Slow K) (hu : 0 < u) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      size (K n) ≤ n ∧ 192*((K n:ℝ)+2)^5 ≤ ((n:ℝ)-1)*u^2 := by
  obtain ⟨B,b⟩ := g (min (1/32768) (u^2/384)) (by positivity)
  refine ⟨B,fun n h => ?_⟩
  have a := b n h
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)] at a
  obtain ⟨i,j⟩ := lt_min_iff.mp a
  have t := slow_size i
  have p : (2:ℝ) ≤ n := by exact_mod_cast size_two t
  exact ⟨t,by linarith only [j,mul_le_mul_of_nonneg_right p (sq_nonneg u)]⟩

theorem uniform_limit {K : ℕ → ℕ} (g : Slow K) (hu : 0 < u) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → Segment n (K n) ∧
      ∀ r : ℕ, 2 ≤ r → r ≤ K n → |travel n r-2| < u := by
  obtain ⟨B,b⟩ := slow_control g hu
  exact ⟨B,fun n e => uniform (b n e).1 hu (b n e).2⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
