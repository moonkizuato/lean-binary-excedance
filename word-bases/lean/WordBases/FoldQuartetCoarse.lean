module
public import WordBases.FoldQuartetSplit

/-! The one-row terms cannot affect the coarse localization of an optimal vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

structure Layout (n i j m a c : ℕ) : Prop where
  hi : 0 < i
  hj : i < j
  hm : 0 < m
  ha : 0 < a
  hc : 0 < c
  total : a+c ≤ n+n
  len : n=j+1+m

theorem Zone.down (h : Zone n z) : z ≤ 1 := by linarith only [h.low]

theorem Zone.short_entry (h : Zone n z) (l : ℕ) (ha : 0 < a) (e : i ≤ n) :
    entry z l i a ≤ 8 := by
  have g : (i:ℝ) ≤ n := by exact_mod_cast e
  refine (entry_le h.pos h.down ha l i).trans ?_
  unfold rate
  linarith only [h.size,h.low,mul_le_mul_of_nonneg_right g (sq_nonneg z),sq_nonneg z]

theorem Zone.together (h : Zone n z) (ha : 0 < a) (hc : 0 < c) (e : a+c ≤ n+n)
    (l k i j m s : ℕ) :
    singlesBoth z l k i j m a s c ≤ 36*z^2 := by
  have g : (a:ℝ)+c ≤ n+n := by exact_mod_cast e
  have v : SparseEnds.side z a + SparseEnds.side z c ≤ 18 := by
    unfold SparseEnds.side
    linarith only [h.size,mul_le_mul_of_nonneg_right g (sq_nonneg z),sq_nonneg z]
  linarith only [double_single z l k i j m a s c,
    (first_channel i).twice h.pos ha l s,(last_channel j m).twice h.pos hc k s,
    mul_le_mul_of_nonneg_left v (sq_nonneg z)]

theorem coarse (h : Zone n z) (g : Layout n i j m a c) (l k s : ℕ) :
    product z l k i j m a s c ≤
      entry z l i a*entry z k m c*((#(Correction.core s i j):ℝ)*z^2) + 1/40 := by
  have y := g.len
  have u := g.hj
  have v := g.total
  have p := h.pos
  have left : singlesLeft z l i j a s ≤ 2*rate z a :=
    (first_channel i).gross p g.ha l (filter_subset ..)
  have right : singlesRight z k i j m c s ≤ 2*rate z c :=
    (last_channel j m).gross p g.hc k (filter_subset ..)
  have mix (x y t : ℝ) (d : t ≤ 2*y) (f : 0 ≤ x) (r : x ≤ 8) (b : 0 ≤ y) :
      z*x*t ≤ z*8*(2*y) :=
    (mul_le_mul_of_nonneg_left d (mul_nonneg p.le f)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r p.le) (by positivity))
  have one := mix _ _ _ left (entry_nn p k m c) (h.short_entry k g.hc (by omega))
    (rate_pos p g.ha).le
  have two := mix _ _ _ right (entry_nn p l i a) (h.short_entry l g.ha (by omega))
    (rate_pos p g.hc).le
  have t : rate z a+rate z c ≤ 15 := by
    have d : (a:ℝ)+c ≤ n+n := by exact_mod_cast v
    unfold rate
    linarith only [h.size,h.low,mul_le_mul_of_nonneg_right d (sq_nonneg z),sq_nonneg z]
  rw [product_eq]
  linarith only [one,two,h.low,h.square,h.together g.ha g.hc v l k i j m s,
    mul_le_mul_of_nonneg_left t p.le]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
