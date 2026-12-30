module
public import WordBases.FoldPeakShort

/-! Two remaining sites. A lag rules out one outside branch at displacement two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem out_two (h : Zone z) (x : ℕ) (hb : b ≤ i) :
    out z i b 2 [x] ≤ z^2 := by
  simpa [cap,D,A] using (single h x).out_le h hb (show 2 ≤ 2+(i-b) by omega) (by omega)

theorem two_pair (h : Zone z) (x : ℕ) (hab : a ≤ b) (hb : b ≤ i) (e : w=(i-a)+(i-b)+2) :
    Two z i a b w x := by
  have a₀ := out_two h x (hab.trans hb)
  have b₀ := out_two h x hb
  have c := (single h x).ready.le (le_refl (i+1)) (le_refl _)
  change _ ≤ z^2 at c
  have u := mul_le_mul_of_nonneg_left c (sq_nonneg z)
  refine ⟨?_,?_,?_⟩
  · rw [split_two z _ (hab.trans hb) hb e]
    simp only [A]
    linarith
  · intro p _
    have f := (single h x).out_zero (d:=2) h p.le (by simp;omega) (by omega)
    rw [split_two z _ (hab.trans hb) hb e]
    have y : z^2 ≤ z := by nlinarith [h.pos,h.upper]
    linarith [mul_le_mul_of_nonneg_left y (sq_nonneg z)]
  intro ea eb eq
  have g : 0 < flow z i a b [w,x] := eq.symm ▸ positive h.pos 2
  have s : x=2 := by
    by_contra p
    rw [flow_invalid z _ _ _ _ (by simp;omega)] at g
    exact (lt_irrefl _ g)
  exact Or.inl (by rw [show w=2 by omega,s];rfl)

theorem two_three (h : Zone z) (x : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+3) : Two z i a b w x := by
  have g : flow z i a b [w,x] ≤ 2*z^2*z := by
    rw [split_three z _ (hab.trans hb) hb e]
    have c := (single h x).less (i:=i) (a:=i+2) (b:=i+1) (q:=2) h
      (by omega) (by omega) (by omega)
    simp [cap,D,A] at c
    have p := (single h x).out_zero (d:=3) h (hab.trans hb) (by simp;omega) (by omega)
    have q := (single h x).out_zero (d:=3) h hb (by simp;omega) (by omega)
    linarith [mul_le_mul_of_nonneg_left c (sq_nonneg z)]
  have ne : flow z i a b [w,x] < A z 2 := by
    linarith [h.short_lt,mul_le_mul_of_nonneg_left h.upper (sq_nonneg z)]
  refine ⟨ne.le,fun _ _ => ?_,fun _ _ eq => (ne.ne eq).elim⟩
  linarith [mul_le_mul_of_nonneg_left h.upper (sq_nonneg z)]

theorem two_long (h : Zone z) (x : ℕ) (hab : a ≤ b) (hb : b ≤ i) (g : 4 ≤ d)
    (e : w=(i-a)+(i-b)+d) : Two z i a b w x := by
  have f := ((single h x).wide h (hab.trans hb) hb (by omega : 2 ≤ d) e).trans
    (mul_le_mul_of_nonneg_left (h.budget_le _ (by omega) g) (sq_nonneg z))
  norm_num [budget,price,cap,D,A,sum_range_succ] at f
  have ne : flow z i a b [w,x] < A z 2 := by linarith [h.short_lt,sq_nonneg z]
  exact ⟨ne.le,fun _ _ => by linarith [pow_pos h.pos 3],fun _ _ eq => (ne.ne eq).elim⟩

theorem two_sites (h : Zone z) (w x : ℕ) (hab : a ≤ b) (hb : b ≤ i) : Two z i a b w x := by
  by_cases p : w=0
  · subst w; exact two_zero h _ hab hb
  by_cases q : w ≤ (i-a)+(i-b)+1
  · exact two_thin h _ hab hb (by omega) q
  by_cases u : w=(i-a)+(i-b)+2
  · exact two_pair h _ hab hb u
  by_cases r : w=(i-a)+(i-b)+3
  · exact two_three h _ hab hb r
  exact two_long (d:=w-((i-a)+(i-b))) h _ hab hb (by omega) (by omega)

theorem pair (h : Zone z) (w x : ℕ) : Bound z [w,x] :=
  extend h (single h _) (fun _ _ _ u p => (two_sites h _ _ u p).here h)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
