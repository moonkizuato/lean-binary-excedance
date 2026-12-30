module
public import WordBases.FoldQuartetMass

/-! A fixed neighborhood of the second support switch. Three adjusted gap widths sum to three times the target width. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def mid (n : ℕ) (z : ℝ) := (scaled n z+4*z-2*z^2)/3

def target (n : ℕ) (z : ℝ) :=
  mid n z^3+z^2*(4+2*mid n z-4*z)

structure Zone (n : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  low : z ≤ 1/10^4
  left : 6749/1000 ≤ scaled n z
  right : scaled n z ≤ 6751/1000

theorem Zone.square (h : Zone n z) : z^2 ≤ 1/10^8 := by
  exact (pow_le_pow_left₀ h.pos.le h.low 2).trans (by norm_num)

theorem Zone.len (h : Zone n z) : 4 ≤ n := by
  by_contra! bad
  have a : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  have w := h.left
  unfold scaled at w
  linarith only [w,mul_le_mul_of_nonneg_right a (sq_nonneg z),h.square]

theorem Zone.size (h : Zone n z) : (n:ℝ)*z^2 ≤ 7 := by
  have x := h.right
  unfold scaled at x
  linarith only [x,h.square]

theorem Zone.middle (h : Zone n z) : 2249/1000 ≤ mid n z ∧ mid n z ≤ 2251/1000 := by
  unfold mid
  constructor
  · linarith only [h.left,h.pos,h.square]
  linarith only [h.right,h.low,sq_nonneg z]

theorem Zone.high (h : Zone n z) : 2 < mid n z := by linarith only [h.middle.1]

theorem Zone.bounded (h : Zone n z) : mid n z < 3 := by linarith only [h.middle.2]

theorem balance (z : ℝ) (e : n=i+b+m+1) :
    rate z i+(b:ℝ)*z^2+rate z m=3*mid n z := by
  have g : (n:ℝ)=i+(b:ℝ)+m+1 := by exact_mod_cast e
  unfold rate mid scaled
  rw [g]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
