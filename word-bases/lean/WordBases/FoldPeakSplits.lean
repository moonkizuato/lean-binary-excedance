module
public import WordBases.FoldPeakCharge

/-! Both exterior choices are priced by the lag of the strip that stays behind. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

def out (z : ℝ) (i b d : ℕ) (v : List ℕ) :=
  z * flow z (i+1) (i+d+(i-b)) b v

theorem Bound.out_le (h : Bound z v) (hz : Zone z) (hb : b ≤ i) (e : q ≤ d+(i-b))
    (pos : 0 < d) : out z i b d v ≤ z^2*cap z (v.length+1) q :=
  h.paid hz hb (by omega) (by omega)

theorem wide_eq (z : ℝ) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+k+1) :
    flow z i a b (w::v) =
      out z i a (k+1) v + out z i b (k+1) v +
      z^2 * ∑ p ∈ range k, flow z (i+1) (i+p+1) (i+k-p) v := by
  rw [active z _ ha hb e,flip z (i+1) (b+w),out,out,
    show b+w=i+(k+1)+(i-a) by omega,show a+w=i+(k+1)+(i-b) by omega]

theorem split_two (z : ℝ) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+2) :
    flow z i a b (w::v) =
      out z i a 2 v + out z i b 2 v + z^2*flow z (i+1) (i+1) (i+1) v := by
  rw [wide_eq z _ ha hb (k:=1) (by omega),sum_range_one]
  simp

theorem split_three (z : ℝ) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+3) :
    flow z i a b (w::v) =
      out z i a 3 v + out z i b 3 v + z^2*(2*flow z (i+1) (i+2) (i+1) v) := by
  rw [wide_eq z _ ha hb (k:=2) (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.sub_zero,
    show i+2-1=i+1 by omega,flip z (i+1) (i+2) (i+1),two_mul]

theorem split_four (z : ℝ) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+4) :
    flow z i a b (w::v) =
      out z i a 4 v + out z i b 4 v +
      z^2*(flow z (i+1) (i+2) (i+2) v+2*flow z (i+1) (i+3) (i+1) v) := by
  rw [wide_eq z _ ha hb (k:=3) (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.sub_zero,
    show i+3-1=i+2 by omega,show i+3-2=i+1 by omega,flip z (i+1) (i+3) (i+1)]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
