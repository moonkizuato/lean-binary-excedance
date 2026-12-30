module
public import WordBases.FoldPeakSplits

/-! Convenient short-length inequalities and the first possible equality case. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem Bound.piece_step (h : Bound z v) (hz : Zone z) (ha : a ≤ i) (hb : b ≤ i)
    (e : a+w ≤ i+1) (hw : 0 < w) :
    piece z i a b v w 0 ≤ z*A z v.length := by
  by_cases g : i < a+w
  · rw [left_price z _ _ ha g]
    exact mul_le_mul_of_nonneg_left (h.ready.le e (by omega)) hz.pos.le
  rw [invalid z _ (by unfold fits;omega)]
  exact mul_nonneg hz.pos.le (positive hz.pos _).le

theorem Bound.out_zero (h : Bound z v) (hz : Zone z) (hb : b ≤ i)
    (e : v.length+1 < d+(i-b)) (pos : 0 < d) :
    out z i b d v ≤ 0 := by
  have p := h.out_le hz hb le_rfl pos
  rw [cap_gt z e,mul_zero] at p
  exact p

theorem Zone.short_lt (h : Zone z) : 2*z^2 < A z 2 := by
  simp only [A]
  nlinarith [pow_pos h.pos 4]

structure Two (z : ℝ) (i a b w x : ℕ) : Prop where
  weak : flow z i a b [w,x] ≤ A z 2
  lag : a < i → b=i → flow z i a b [w,x] ≤ z^2*(1+z)
  aligned : a=i → b=i → flow z i a b [w,x]=A z 2 → Shape z [w,x]

theorem Two.here (h : Zone z) (e : Two z i a b w x) : Here z i a b [w,x] :=
  ⟨e.weak,fun p q _ => h.save_two.down h.pos (e.lag p q),e.aligned⟩

theorem single_le (h : Zone z) (w x : ℕ) (a : ℕ) (hb : b ≤ i) (hw : 0 < w) :
    piece z i a b [x] w 0 ≤ z^2 := by
  simpa [cap,D,A] using (single h x).outer (a:=a) h hb (Or.inr le_rfl : i+1 ≤ a+w ∨ 1 ≤ 1) hw

theorem two_thin (h : Zone z) (x : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (hw : 0 < w) (e : w ≤ (i-a)+(i-b)+1) :
    Two z i a b w x := by
  have ne : flow z i a b [w,x] < A z 2 := by
    rw [thin z _ hw e]
    linarith [h.short_lt,single_le h w x a hb hw,
      single_le h w x b (hab.trans hb) hw]
  refine ⟨ne.le,?_,fun _ _ eq => (ne.ne eq).elim⟩
  intro u eb
  subst b
  rw [thin z _ hw e]
  have q := (single h x).piece_step h u.le le_rfl (show a+w ≤ i+1 by omega) hw
  change _ ≤ z*z^2 at q
  linarith [single_le h w x i u.le hw]

theorem two_zero (h : Zone z) (x : ℕ) (hab : a ≤ b) (hb : b ≤ i) :
    Two z i a b 0 x := by
  have q := (single h x).ready.le (show a ≤ i+1 by omega) (show b ≤ i+1 by omega)
  change _ ≤ z^2 at q
  rw [← flow_zero] at q
  have ne : flow z i a b [0,x] < A z 2 := by linarith [h.short_lt,sq_nonneg z]
  exact ⟨ne.le,fun _ _ => by linarith [pow_pos h.pos 3],fun _ _ e => (ne.ne e).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
