module
public import WordBases.FoldPeakForced

/-! Prices for a single advance and for each interior split. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem Bound.raw (h : Bound z v) (hz : Zone z) (e : i+q ≤ max a b ∨ q ≤ 1) :
    flow z (i+1) a b v ≤ cap z (v.length+1) q := by
  refine (h.stay ..).trans ?_
  conv_lhs => rw [← cap_succ]
  exact hz.anti _ (by omega)

theorem Bound.less (h : Bound z v) (hz : Zone z) (g : i < max a b) (ne : a≠b)
    (e : i+q ≤ max a b) :
    flow z (i+1) a b v ≤ z*cap z (v.length+1) q := by
  refine (h.extra (i+1) a b (by omega) ne).trans ?_
  apply mul_le_mul_of_nonneg_left _ hz.pos.le
  conv_lhs => rw [← cap_succ]
  exact hz.anti _ (by omega)

theorem Bound.outer (h : Bound z v) (hz : Zone z) (hb : b ≤ i) (e : i+q ≤ a+w ∨ q ≤ 1)
    (hw : 0 < w) :
    piece z i a b v w 0 ≤ z^2*cap z (v.length+1) q := by
  by_cases p : fits i a w
  · have ⟨l,r⟩ := p.resolve_left (by omega)
    rw [left_price z _ _ l r,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.less hz (by omega) (by omega) (by omega)) hz.pos.le
  rw [invalid z _ (fun g => p g.1)]
  exact mul_nonneg (sq_nonneg _) (hz.nonneg ..)

theorem Bound.paid (h : Bound z v) (hz : Zone z) (hb : b ≤ i) (e : i+q ≤ a) (g : i < a) :
    z*flow z (i+1) a b v ≤ z^2*cap z (v.length+1) q := by
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.less hz (by omega) (by omega) (by omega)) hz.pos.le

theorem budget_split (z : ℝ) (n : ℕ) (h : 2≤d) :
    budget z n d=cap z n d + cap z n d + ∑ p ∈ range (d-1),price z n d (p+1) := by
  rw [budget,sum_range_succ]
  have e : ∑ p ∈ range d, price z n d p =
      (∑ p ∈ range (d-1), price z n d (p+1)) + price z n d 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤d by omega),sum_range_succ']
    rw [Nat.sub_add_cancel (by omega : 1≤d)]
  rw [e,show price z n d d=cap z n d by simp [price],
    show price z n d 0=cap z n d by simp [price]]
  ring

theorem Bound.wide (h : Bound z v) (hz : Zone z) (ha : a ≤ i) (hb : b ≤ i)
    (hd : 2≤d) (e : w=(i-a)+(i-b)+d) :
    flow z i a b (w::v) ≤ z^2*budget z (v.length+1) d := by
  rw [active z _ ha hb (show w=(i-a)+(i-b)+(d-1)+1 by omega),budget_split z _ hd,
    mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  · rw [flip z (i+1) (b+w)]
    exact h.paid hz ha (by omega) (by omega)
  · exact h.paid hz hb (by omega) (by omega)
  refine sum_le_sum (fun p hp => ?_)
  have := mem_range.mp hp
  rw [price]
  exact h.raw hz (by omega)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
