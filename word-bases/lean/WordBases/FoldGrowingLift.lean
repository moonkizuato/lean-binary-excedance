module
public import WordBases.FoldGrowingRestriction

/-! Reweight every occupied site. The choices one and two cover the original mass and the normalized half-weight test with the same argument. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

structure Lift (z α t : ℝ) : Prop where
  pos : 0 < t
  lower : 1 ≤ α
  upper : α ≤ 2
  scale : α*t=z

theorem Lift.ap (a₀ : Lift z α t) : 0 < α := zero_lt_one.trans_le a₀.lower

theorem Lift.zp (a₀ : Lift z α t) : 0 < z := a₀.scale ▸ mul_pos a₀.ap a₀.pos

def stamp (α : ℝ) (ls : List ℕ) := α^(2*occupied ls)

def strip (α t : ℝ) (i j s : ℕ) (ls : List ℕ) := stamp α ls * band t i j s ls

theorem Lift.stamp_nn (a₀ : Lift z α t) (ls : List ℕ) : 0 ≤ stamp α ls :=
  pow_nonneg a₀.ap.le _

theorem Lift.strip_nn (a₀ : Lift z α t) (i j s : ℕ) (ls : List ℕ) :
    0 ≤ strip α t i j s ls := mul_nonneg (a₀.stamp_nn _) (band_nn a₀.pos ..)

theorem stamp_cons (α : ℝ) (hw : 0 < w) (ls : List ℕ) :
    stamp α (w::ls)=α^2*stamp α ls := by
  rw [stamp,occupied,ite_eq_right hw.ne',mul_add,mul_one,pow_add,stamp]

theorem stamp_skip (α : ℝ) (l : ℕ) (ls : List ℕ) :
    stamp α (List.replicate l 0 ++ ls)=stamp α ls := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ,List.cons_append,← ih]
    rw [stamp,occupied,ite_eq_left rfl,zero_add,stamp]

theorem strip_skip (α t : ℝ) (i j s l : ℕ) (ls : List ℕ) :
    strip α t i j s (List.replicate l 0 ++ ls)=strip α t (i+l) j s ls := by
  rw [strip,stamp_skip,band_skip,strip]

theorem Lift.single (a₀ : Lift z α t) (hw : 0 < w) (hj : j ≤ i) (s : ℕ) (ls : List ℕ) :
    strip α t i j s (w::ls) ≤ slots z s j i * strip α t (i+1) i (s+w) ls +
      2*α*z*strip α t (i+1) j (s+w) ls := by
  rw [strip]
  refine (mul_le_mul_of_nonneg_left (one_bound a₀.pos hw hj s ls) (a₀.stamp_nn _)).trans_eq ?_
  rw [stamp_cons α hw,← a₀.scale,slots,slots,strip,strip]
  ring

theorem Lift.single_le (a₀ : Lift z α t) (hw : 0 < w) (hj : j ≤ i) (s : ℕ) (ls : List ℕ) :
    strip α t i j s (w::ls) ≤ slots z s j i * strip α t (i+1) i (s+w) ls +
      4*z*strip α t (i+1) j (s+w) ls := by
  exact (a₀.single hw hj s ls).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right a₀.upper a₀.zp.le] : 2*α*z ≤ 4*z)
      (a₀.strip_nn ..)))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
