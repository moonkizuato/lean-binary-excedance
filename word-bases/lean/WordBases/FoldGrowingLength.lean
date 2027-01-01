module
public import WordBases.FoldGrowingBracket

/-! An explicit cubic length condition makes all samples in a growing interval admissible. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem small_weight (hC : 8 ≤ C) (f : 1156*C^3 ≤ (n:ℝ)-1)
    (hz : 0 < z) (a : scaled n z+1 ≤ C) : Light n z ∧ 34*z*C < 1 := by
  have g : 0 < C := by linarith only [hC]
  have v : 34*z*C < 1 := by
    by_contra! d
    have b₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one d 2) g.le
    unfold scaled at a
    linarith only [a,b₀,mul_le_mul_of_nonneg_right f (sq_nonneg z)]
  have q₀ := mul_le_mul_of_nonneg_right hC hz.le
  exact ⟨⟨hz,by linarith only [v,q₀,hz],by
    linarith only [mul_le_mul_of_nonneg_right a hz.le,mul_pos hz g,v]⟩,v⟩

theorem length_two (hC : 8 ≤ C) (f : 1156*C^3 ≤ (n:ℝ)-1) : 2 ≤ n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hC 3
  have t₀ : (2:ℝ) ≤ n := by linarith only [f,h]
  exact_mod_cast t₀

theorem sampled_only (hr : 0 < r) (hC : 8 ≤ C) (f : 1156*C^3 ≤ (n:ℝ)-1)
    (hx : 0 < x) (a : x+1 ≤ C) (b₀ : junction r ≤ C)
    (l₀ : r=1 ∨ junction (r-1)+1/2 ≤ x) (u₀ : x+1/2 ≤ junction r) :
    Light n (sample x n) ∧ Only n (sample x n) r := by
  have hn := length_two hC f
  obtain ⟨p,e⟩ := sample_spec hx hn
  obtain ⟨q₀,t₀⟩ := small_weight hC f p (by rw [e]; exact a)
  exact ⟨q₀,q₀.isolate hn hr hC b₀ t₀ (by rw [e]; exact l₀) (by rw [e]; exact u₀)⟩

theorem single_switch (hr : 0 < r) (hC : 8 ≤ C) (f : 1156*C^3 ≤ (n:ℝ)-1)
    (a : junction r+3/2 ≤ C) (b₀ : junction (r+1) ≤ C) :
    Switch n r (threshold n r) ∧ Light n (threshold n r) ∧
      |scaled n (threshold n r)-junction r| ≤ 17*threshold n r*C ∧
      17*threshold n r*C < 1/2 := by
  have hn := length_two hC f
  have l₀ : 0 < junction r-1/2 := by linarith only [junction_min hr]
  have u₀ : junction r-1/2 < junction r+1/2 := by linarith
  have p₀ := l₀.trans u₀
  have w₀ : junction r ≤ C := by linarith only [a]
  obtain ⟨m₀,q₀⟩ := sampled_only hr hC f l₀ (by linarith only [a]) w₀ (lower_gap hr)
    (by linarith)
  obtain ⟨m₁,q₁⟩ := sampled_only (by omega : 0 < r+1) hC f p₀ (by linarith only [a])
    b₀ (Or.inr (by simp)) (upper_gap hr)
  obtain ⟨z₀,_,j₀,s₀⟩ := m₁.switch_between hn m₀.pos (sample_increasing l₀ u₀ hn) q₀ q₁
  have d := (scaled_mono hn s₀.pos j₀).trans_eq (sample_spec p₀ hn).2
  have c₀ : scaled n z₀+1 ≤ C := by linarith only [d,a]
  obtain ⟨p,t₀⟩ := small_weight hC f s₀.pos c₀
  rw [s₀.value]
  exact ⟨s₀,p,p.location hn s₀ hr hC (by linarith only [c₀]) w₀,by linarith only [t₀]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
