module
public import WordBases.FoldPeakSecond

/-! Three sites, including the two outer displacements and the bound for a thin split. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem below_three (h : Zone z) (e : flow z i a b [w,x,y] ≤ A z 2) :
    Here z i a b [w,x,y] := by
  have ne := e.trans_lt h.start.2.2.1
  exact ⟨ne.le,fun _ _ _ => h.save_three.1.down h.pos e,fun _ _ eq => (ne.ne eq).elim⟩

theorem three_thin (h : Zone z) (x y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (hw : 0 < w) (e : w ≤ (i-a)+(i-b)+1) :
    Here z i a b [w,x,y] := by
  have p := small_single h x y (hab.trans hb) hb hw
  have q := small_single h x y hb (hab.trans hb) hw
  have ne : flow z i a b [w,x,y] < A z 3 := by
    rw [thin z _ hw e]
    linarith [h.start.2.2.2,p.1,q.1]
  refine ⟨ne.le,?_,fun _ _ eq => (ne.ne eq).elim⟩
  intro u s _
  apply h.save_three.2.1.down h.pos
  rw [thin z _ hw e]
  by_cases g : a+w=i+1
  · linarith [p.1,q.2 (by omega)]
  linarith [p.2 g,q.1]

theorem three_long (h : Zone z) (x y : ℕ) (hab : a ≤ b) (hb : b ≤ i) (g : 5 ≤ d)
    (e : w=(i-a)+(i-b)+d) : Here z i a b [w,x,y] := by
  have f := ((pair h x y).wide h (hab.trans hb) hb (by omega : 2 ≤ d) e).trans
    (mul_le_mul_of_nonneg_left (h.budget_le _ (by omega) g) (sq_nonneg z))
  norm_num [budget,price,cap,D,A,sum_range_succ] at f
  exact below_three h (by linarith [h.short_lt])

theorem three_four (h : Zone z) (x y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+4) : Here z i a b [w,x,y] := by
  apply below_three h
  rw [split_four z _ (hab.trans hb) hb e]
  have u := (pair h x y).out_zero (d:=4) h (hab.trans hb) (by simp;omega) (by omega)
  have v := (pair h x y).out_zero (d:=4) h hb (by simp;omega) (by omega)
  have r := (pair h x y).raw (q:=3) (i:=i) (a:=i+3) (b:=i+1) h (by omega)
  simp [cap,D,A] at r
  have s : flow z (i+1) (i+2) (i+2) [x,y] ≤ z^2 := by
    by_cases f : x=0
    · rw [f,flow_zero]
      exact (single h y).ready.le le_rfl le_rfl
    rw [forced z _ _ _ (by omega),invalid z _ (by unfold fits;omega)]
    exact sq_nonneg _
  simp only [A]
  linarith [mul_le_mul_of_nonneg_left r (sq_nonneg z),
    mul_le_mul_of_nonneg_left s (sq_nonneg z)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
