module
public import WordBases.FoldDiluteMeans

/-! A polynomial potential on a bounded length interval absorbs an error at every mark, even if their number grows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def cushion (B : ℕ) (x : ℝ) := (1+x/B)^(2*B)

def ceiling (B : ℕ) : ℝ := 2^(2*B)

theorem one_le_ceiling (B : ℕ) : 1 ≤ ceiling B :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem ceiling_pos (B : ℕ) : 0 < ceiling B :=
  lt_of_lt_of_le zero_lt_one (one_le_ceiling B)

theorem cushion_ge (hx : 0 ≤ x) (B : ℕ) : 1 ≤ cushion B x :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem cushion_le (hB : 0 < B) (hx : 0 ≤ x) (h : x ≤ B) :
    cushion B x ≤ ceiling B := by
  have b : (0:ℝ) < B := by positivity
  have : x / (B:ℝ) ≤ 1 := (div_le_one b).mpr h
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem cushion_step (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ B) :
    y*cushion B x + 1 ≤ cushion B (x+y) := by
  have b : (0:ℝ) < B := by positivity
  have d : 0 < B+x := by positivity
  have r : (1+y) ≤ (1 + y/(B+x))^(2*B) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [div_nonneg hy d.le]) _)
    push_cast
    rw [← mul_div_assoc]
    exact add_le_add_right ((le_div_iff₀ d).mpr (by nlinarith)) _
  have e : 1 + (x+y)/B = (1+y/(B+x))*(1+x/B) := by
    field_simp
    ring
  have u := cushion_ge hx B
  calc
    _ ≤ (1+y)*cushion B x := by linarith
    _ ≤ (1+y/(B+x))^(2*B)*cushion B x :=
      mul_le_mul_of_nonneg_right r (by linarith)
    _ = _ := by rw [cushion,cushion,e,mul_pow]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
