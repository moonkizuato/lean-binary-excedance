module
public import WordBases.FoldQuartetExceptions

/-! The deficit in the double-row terms pays for both mixed sums with a strictly positive margin. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def penalty (z : ℝ) (l k i j m a s c : ℕ) :=
  2*((rate z i-entry z l i a)+(rate z m-entry z k m c)) +
    (loss s i j:ℝ)*z^2/5

def base (z : ℝ) (i j m : ℕ) := rate z i * rate z m * span z i j

theorem fill_sum (z : ℝ) (s i j : ℕ) :
    filled z s i j+(loss s i j:ℝ)*z^2=span z i j := by
  unfold filled span
  rw [← add_mul,← Nat.cast_add,capacity]

theorem paid (h : Zone n z) (g : Layout n i j m a c) (b : Large z l k i j m a s c) :
    product z l k i j m a s c + penalty z l k i j m a s c ≤
      base z i j m + singlesBoth z l k i j m a s c := by
  have v : (lowCount s i j:ℝ)+highCount s i j ≤ 2*loss s i j := by
    exact_mod_cast scarce b.core
  have t := shared b.left b.right v (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have r := outer_cost h b.left b.right (entry_le h.pos h.down g.ha l i)
    (entry_le h.pos h.down g.hc k m) b.width
  have f : singlesLeft z l i j a s ≤
      4*(rate z i-entry z l i a)+(lowCount s i j:ℝ)*z :=
    (first_channel i).mixed h.pos h.down g.ha l (filter_subset ..)
  have d : singlesRight z k i j m c s ≤
      4*(rate z m-entry z k m c)+(highCount s i j:ℝ)*z :=
    (last_channel j m).mixed h.pos h.down g.hc k (filter_subset ..)
  have w := congrArg (fun y => entry z l i a*entry z k m c*y) (fill_sum z s i j)
  rw [product_eq,penalty,base]
  unfold filled at w
  linarith only [w,r,mul_le_mul_of_nonneg_left t (sq_nonneg z),
    mul_le_mul_of_nonneg_left f (mul_nonneg h.pos.le (entry_nn h.pos k m c)),
    mul_le_mul_of_nonneg_left d (mul_nonneg h.pos.le (entry_nn h.pos l i a))]

theorem base_bound (h : Zone n z) (g : Layout n i j m a c) :
    base z i j m ≤ mid n z^3-(span z i j-mid n z)^2/2 :=
  deficit h (rate_pos h.pos g.hi).le (rate_pos h.pos g.hm).le
    (by unfold span; positivity) (g.total_width z).le

theorem small_penalty (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    penalty z l k i j m a s c ≤ 28*z^2 := by
  have d := paid h g (localize h g w)
  have t := h.together g.ha g.hc g.total l k i j m s
  linarith only [w,d,t,useful_lower h,base_bound h g,sq_nonneg (span z i j-mid n z)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
