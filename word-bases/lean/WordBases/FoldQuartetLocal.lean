module
public import WordBases.FoldQuartetCoarse

/-! A deficit bound for three nonnegative factors of prescribed total. Every factor in a winning product is strictly larger than 2.1. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem deficit (h : Zone n z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (e : x+y+u ≤ 3*mid n z) :
    x*y*u ≤ mid n z^3-(u-mid n z)^2/2 := by
  have g := pow_le_pow_left₀ (add_nonneg hx hy)
    (show x+y ≤ 3*mid n z-u by linarith only [e]) 2
  have t : 4*x*y ≤ (3*mid n z-u)^2 := by linarith only [g,sq_nonneg (x-y)]
  have v : 0 ≤ 4*mid n z-u-2 := by linarith only [e,h.high,hx,hy]
  linarith only [mul_le_mul_of_nonneg_right t hu,
    mul_nonneg v (sq_nonneg (u-mid n z))]

theorem near (h : Zone n z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (e : x+y+u ≤ 3*mid n z) (v : mid n z^3 ≤ x*y*u+1/40) :
    21/10 < u := by
  by_contra! b
  have g := pow_le_pow_left₀ (add_nonneg hx hy)
    (show x+y ≤ 3*mid n z-u by linarith only [e]) 2
  have t : 4*x*y ≤ (3*mid n z-u)^2 := by linarith only [g,sq_nonneg (x-y)]
  have a : 0 ≤ 4*mid n z-u-6 := by linarith only [b,h.middle.1]
  have w := pow_le_pow_left₀ (show (0:ℝ) ≤ 7/50 by norm_num)
    (show 7/50 ≤ mid n z-u by linarith only [h.middle.1,b]) 2
  linarith only [mul_le_mul_of_nonneg_right t hu,v,w,
    mul_nonneg a (sq_nonneg (u-mid n z))]

abbrev span (z : ℝ) (i j : ℕ) := ((j-i:ℕ):ℝ)*z^2
abbrev filled (z : ℝ) (s i j : ℕ) := (#(Correction.core s i j):ℝ)*z^2

theorem filled_le (z : ℝ) (s i j : ℕ) : filled z s i j ≤ span z i j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cut_count s j i)) (sq_nonneg z)

theorem Layout.total_width (g : Layout n i j m a c) (z : ℝ) :
    rate z i + rate z m + span z i j = 3*mid n z := by
  have := g.len
  have := g.hj
  rw [add_right_comm]
  exact balance z (by omega : n=i+(j-i)+m+1)

structure Large (z : ℝ) (l k i j m a s c : ℕ) : Prop where
  left : 21/10 < entry z l i a
  right : 21/10 < entry z k m c
  core : 0 < #(Correction.core s i j)
  width : 21/10 < span z i j

theorem localize (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    Large z l k i j m a s c := by
  have e := entry_le h.pos h.down g.ha l i
  have f := entry_le h.pos h.down g.hc k m
  have t := filled_le z s i j
  have r : entry z l i a+entry z k m c+filled z s i j ≤ 3*mid n z :=
    (add_le_add (add_le_add e f) t).trans_eq (g.total_width z)
  have p := entry_nn h.pos l i a
  have q := entry_nn h.pos k m c
  have u : 0 ≤ filled z s i j := by unfold filled; positivity
  have v : mid n z^3 ≤ entry z l i a*entry z k m c*filled z s i j+1/40 := by
    linarith only [le_trans (useful_lower h) (w.trans (coarse h g l k s)),sq_nonneg z]
  have k₁ := near h p q u r v
  refine ⟨near h q u p (by linarith only [r]) (by linarith only [v]),
    near h p u q (by linarith only [r]) (by linarith only [v]),?_,k₁.trans_le t⟩
  by_contra! b
  have b' : #(Correction.core s i j)=0 := by omega
  norm_num [filled,b'] at k₁

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
