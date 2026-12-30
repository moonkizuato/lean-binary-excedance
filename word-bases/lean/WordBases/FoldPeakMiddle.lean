module
public import WordBases.FoldPeakRival

/-! At displacement two the next digit controls both outside branches. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem tail_small (h : Zone z) (i y : ℕ) (e : x=0 ∨ 4≤x) :
    flow z i i i [x,y] ≤ z^2 := by
  rcases e with rfl|p
  · rw [flow_zero]
    exact (single h y).ready.le (by omega) (by omega)
  have f := ((single h y).wide h (le_refl i) (le_refl i) (show 2≤x by omega)
    (show x=(i-i)+(i-i)+x by omega)).trans
    (mul_le_mul_of_nonneg_left (h.budget_le _ (by omega) p) (sq_nonneg z))
  norm_num [budget,price,cap,D,A,sum_range_succ] at f
  exact f

theorem tail_three (h : Zone z) (i y : ℕ) :
    flow z i i i [3,y] ≤ 2*z^2*z := by
  rw [split_three z _ (le_refl i) le_rfl (by omega)]
  have g := (single h y).out_zero (d:=3) h (le_refl i) (by simp) (by omega)
  have u := (single h y).less (i:=i) (a:=i+2) (b:=i+1) (q:=2) h
    (by omega) (by omega) (by omega)
  simp [cap,D,A] at u
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg z)]

theorem three_center (h : Zone z) (y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+2) (p : 0 < x) (q : x ≤ 2) :
    Here z i a b [w,x,y] := by
  have f := out_low h y (hab.trans hb) p q
  have g := out_low h y hb p q
  have t := (two_sites h x y (le_refl (i+1)) le_rfl)
  have u := mul_le_mul_of_nonneg_left t.weak (sq_nonneg z)
  refine ⟨?_,?_,?_⟩
  · rw [split_two z _ (hab.trans hb) hb e]
    change _ ≤ A z 3
    rw [A, show A z 1=z^2 by rfl]
    linarith
  · intro ha _ _
    rw [split_two z _ (hab.trans hb) hb e,out_miss z _ ha p q]
    apply h.save_three.2.2.1.down h.pos
    linarith
  intro ha eb eq
  rw [split_two z _ (hab.trans hb) hb e] at eq
  change _ = A z 3 at eq
  rw [A, show A z 1=z^2 by rfl] at eq
  have eq' : flow z (i+1) (i+1) (i+1) [x,y]=A z 2 := by
    refine t.weak.eq_or_lt.resolve_right (fun r => ?_)
    linarith [mul_lt_mul_of_pos_left r (pow_pos h.pos 2)]
  rcases t.aligned rfl rfl eq' with r|r
  · exact Or.inl (by rw [show w=2 by omega, r];rfl)
  simp at r

theorem three_off (h : Zone z) (y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+2) : Here z i a b [w,3,y] := by
  have r : flow z i a b [w,3,y] ≤ 2*z^2*z*(1+z^2) := by
    rw [split_two z _ (hab.trans hb) hb e]
    have f := out_three (single h y) h (hab.trans hb)
    have g := out_three (single h y) h hb
    simp [cap,D,A] at f g
    linarith [mul_le_mul_of_nonneg_left (tail_three h (i+1) y) (sq_nonneg z)]
  have ne : flow z i a b [w,3,y] < A z 3 := by
    rcases lt_or_eq_of_le h.upper with p|p
    · exact r.trans_lt (h.save_three.2.2.2.1.1.trans_lt
        (mul_lt_of_lt_one_left (positive h.pos _) p))
    subst z
    norm_num [A] at r ⊢
    linarith
  exact ⟨ne.le,fun _ _ _ => h.save_three.2.2.2.1.down h.pos r,fun _ _ eq => (ne.ne eq).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
