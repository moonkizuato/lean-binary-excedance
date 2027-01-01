module
public import WordBases.FoldGrowingRoof

/-! A linear allowance in the scaled distance pays for two consecutive one-row moves. The endpoint cost is paid only once. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

structure Light (n : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  low : 128*z ≤ 1
  small : 32*(scaled n z+1)*z ≤ 1

def allowance (z x : ℝ) := 4*z + 32*z^2*(x+1)

def target (z x : ℝ) (r : ℕ) := max (term x r) (roof x/2) + allowance z x * roof x

theorem allowance_min (hx : 0 ≤ x) (z : ℝ) : 4*z ≤ allowance z x :=
  le_add_of_nonneg_right (by positivity)

theorem Light.limit (p : Light n z) (a : x ≤ scaled n z) : allowance z x ≤ 5*z := by
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right p.small p.pos.le,
    mul_le_mul_of_nonneg_right a (sq_nonneg z)]

theorem target_half (hz : 0 < z) (hx : 0 ≤ x) (r : ℕ) :
    roof x/2 ≤ target z x r := by
  have e := roof_pos hx
  have a : 0 ≤ allowance z x := by unfold allowance; positivity
  exact le_trans (le_max_right ..) (le_add_of_nonneg_right (mul_nonneg a e.le))

theorem Light.target_le (p : Light n z) (hx : 0 ≤ x) (a : x ≤ scaled n z) (r : ℕ) :
    target z x r ≤ 9/8 * roof x := by
  have e := roof_pos hx
  have b : max (term x r) (roof x/2) ≤ roof x :=
    max_le ((roof_spec hx).1 r) (by linarith only [e])
  unfold target
  linarith only [b,mul_le_mul_of_nonneg_right
    (show allowance z x ≤ 1/8 by linarith only [p.limit a,p.low]) e.le]

theorem target_step (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    y * target z x r + 32*z^2*roof (x+y) ≤ target z (x+y) (r+1) := by
  have a : y * max (term x r) (roof x/2) ≤ max (term (x+y) (r+1)) (roof (x+y)/2) := by
    rw [mul_max_of_nonneg _ _ hy]
    exact max_le_max (product_step hx hy _) (by linarith only [roof_step hx hy])
  unfold target allowance
  linarith only [a,mul_le_mul_of_nonneg_left (roof_step hx hy) hz.le,
    mul_le_mul_of_nonneg_left (roof_slack hx hy) (sq_nonneg z)]

theorem Light.down (p : Light n z) (hn : 2 ≤ n) (hy : 0 < y) (a : y ≤ z) :
    Light n y := by
  have u : scaled n y ≤ scaled n z := by
    rcases lt_or_eq_of_le a with b|rfl
    · exact (scaled_mono hn hy b).le
    exact le_rfl
  have v := scaled_nonneg (show 1 ≤ n by omega) z
  exact ⟨hy,by linarith only [a,p.low],le_trans
    (mul_le_mul (by linarith only [u]) a hy.le (by positivity)) p.small⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
