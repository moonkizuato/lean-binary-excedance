module
public import WordBases.FoldPeakSynthesis

/-! A linear budget in the sum of the remaining digits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def side (z : ℝ) (a : ℕ) := 2+((a:ℝ)-1)*z^2

def total (z : ℝ) (a b : ℕ) := (side z a+side z b)/2

def cost (z : ℝ) (w : ℕ) := (w:ℝ)*z^2/2

def Light (z : ℝ) (n : ℕ) := (((n:ℝ)-1)*z^2)^2+8*z^2 < 4

def Room (z H : ℝ) := (H-2)^2+8*z^2 < 4

theorem side_two (z : ℝ) (h : 0 < a) : 2 ≤ side z a := by
  have p : (1:ℝ) ≤ a := by exact_mod_cast h
  unfold side
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p) (sq_nonneg _))

theorem side_pos (z : ℝ) (h : 0 < a) : 0 < side z a :=
  lt_of_lt_of_le (by norm_num) (side_two _ h)

theorem total_two (z : ℝ) (h : 0 < a) (g : 0 < b) : 2 ≤ total z a b := by
  rw [total]; linarith [side_two z h, side_two z g]

theorem total_ge (z : ℝ) (h : 0 < a) (g : 0 < b) : 0 < total z a b :=
  lt_of_lt_of_le (by norm_num) (total_two _ h g)

theorem total_eq (z : ℝ) (e : a+b=2*n) : total z a b = side z n := by
  have p : (a:ℝ)+b=2*n := by exact_mod_cast e
  unfold total side
  linarith [congrArg (fun x => x*z^2) p]

theorem total_step (z : ℝ) (a b w : ℕ) :
    total z a (w+b) - total z a b = cost z w := by
  simp only [total,side,cost,Nat.cast_add]
  ring

theorem cost_pos (hz : 0 < z) (hw : 0 < w) : 0 < cost z w := by
  rw [cost]; positivity

theorem Light.room (h : Light z n) (e : a+b=2*n) : Room z (total z a b) := by
  rw [total_eq z e,Room,side,add_sub_cancel_left]
  exact h

theorem Room.down (h : Room z y) (g : 2 ≤ x) (k : x ≤ y) : Room z x := by
  unfold Room at h ⊢
  nlinarith

theorem Room.low (h : Room z y) : 2*z^2 < 1 := by
  unfold Room at h
  linarith [sq_nonneg (y-2)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
