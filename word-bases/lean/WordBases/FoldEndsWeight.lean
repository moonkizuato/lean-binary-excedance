module
public import WordBases.FoldEndsExamples

/-! For each length the two explicit competitors cross at most once as the weight increases. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def factor (z : ℝ) (i : ℕ) := 2+((i:ℝ)-1)*z

def normalized (z : ℝ) (n : ℕ) :=
  factor z (lower n)*factor z (higher n)-((n:ℝ)-1)

theorem factor_pos (hx : 0 ≤ x) (hi : 0 < i) : 0 < factor x i := by
  have g : 0 ≤ (i:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hi)
  unfold factor
  positivity

theorem factor_le (e : x ≤ y) (hi : 0 < i) : factor x i ≤ factor y i := by
  have g : 0 ≤ (i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
  unfold factor
  exact add_le_add_right (mul_le_mul_of_nonneg_left e g) _

theorem normalized_le (hx : 0 ≤ x) (e : x ≤ y) (hn : 3 ≤ n) :
    normalized x n ≤ normalized y n := by
  obtain ⟨p,q,_⟩ := halves hn
  exact sub_le_sub_right
    (mul_le_mul (factor_le e p) (factor_le e q) (factor_pos hx q).le (factor_pos (hx.trans e) p).le) _

theorem scaled_gap (z : ℝ) (n : ℕ) :
    splitValue z n-side z n = z^2*normalized z n-2 := by
  unfold splitValue normalized factor rate side
  ring

theorem higher_weight (hx : 0 < x) (e : x < y) (hn : 3 ≤ n)
    (h : side x n ≤ splitValue x n) : side y n < splitValue y n := by
  rw [← sub_nonneg,scaled_gap] at h
  have p : 0 < normalized x n :=
    pos_of_mul_pos_right (by linarith : 0 < x^2*normalized x n) (sq_nonneg x)
  have q := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ e hx.le (by decide : 2 ≠ 0)) p
  rw [← sub_pos,scaled_gap]
  linarith only [h,q,mul_le_mul_of_nonneg_left (normalized_le hx.le e.le hn) (sq_nonneg y)]

theorem lower_weight (hx : 0 < x) (e : x < y) (hn : 3 ≤ n)
    (h : splitValue y n ≤ side y n) : splitValue x n < side x n :=
  lt_of_not_ge (fun t => (higher_weight hx e hn t).not_ge h)


theorem rate_bounds (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) (hi : 0 < i) :
    0 ≤ rate x i ∧ rate x i ≤ rate y i ∧ rate y i ≤ (i:ℝ)+1 ∧
    rate y i-rate x i ≤ 2*(i:ℝ)*(y-x) := by
  have h : 0 ≤ (i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
  have a := pow_le_pow_left₀ hx e 2
  have b := pow_le_pow_left₀ (hx.trans e) hy 2
  have c : y^2-x^2 ≤ 2*(y-x) := by nlinarith
  unfold rate
  refine ⟨by positivity,?_,?_,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_left a h]
  · linarith only [hy,mul_le_mul_of_nonneg_left b h]
  linarith only [mul_le_mul_of_nonneg_left c h]

theorem gap_upper (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) (hn : 3 ≤ n) :
    (splitValue y n-side y n)-(splitValue x n-side x n) ≤
      (2*lower n*((higher n:ℝ)+1)+2*higher n*((lower n:ℝ)+1))*(y-x) := by
  obtain ⟨p,q,_⟩ := halves hn
  obtain ⟨p₀,p₁,p₂,p₃⟩ := rate_bounds hx e hy p
  obtain ⟨q₀,q₁,q₂,q₃⟩ := rate_bounds hx e hy q
  have t : side x n ≤ side y n := by
    rw [side,side]
    have g : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx e 2) g]
  have f := mul_le_mul p₃ q₂ (q₀.trans q₁) (by have := sub_nonneg.mpr e;positivity)
  have g := mul_le_mul q₃ (p₁.trans p₂) p₀ (by have := sub_nonneg.mpr e;positivity)
  rw [splitValue,splitValue]
  linarith only [f,g,t]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
