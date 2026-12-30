module
public import WordBases.FoldEndsCaps

/-! The restricted mass, total mass and single-state bounds advance together through a positive digit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

def distance (z : ℝ) (n i : ℕ) := ((n:ℝ)-1-i)*z^2

structure Control (z : ℝ) (n i : ℕ) (v : List ℕ) : Prop where
  full : ∀ s, volume z i v (antidiagonal s) ≤ whole (occupied v)
  part : ∀ j, j < i → ∀ s, volume z i v (cut s j) ≤ restricted z (distance z n j) (occupied v)
  single : ∀ a b, flow z i a b v ≤ point z (occupied v)

theorem distance_nonneg (z : ℝ) (g : i < n) : 0 ≤ distance z n i := by
  have p : (i:ℝ)+1 ≤ n := by exact_mod_cast g
  exact mul_nonneg (by linarith) (sq_nonneg z)

theorem Window.dist (h : Window z n) (i : ℕ) :
    distance z n i ≤ 11/2 := by
  unfold distance
  unfold Window at h
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sq_nonneg z)]

theorem Window.full (h : Window z n) (hz : 0 < z) (low : z ≤ 1/512) (i : ℕ) :
    distance z n i + ((i+1:ℕ):ℝ)*z^2 ≤ 551/100 := by
  rw [distance,Nat.cast_add,Nat.cast_one]
  unfold Window at h
  linarith only [h,pow_le_pow_left₀ hz.le low 2]

theorem shift_distance (z : ℝ) (n : ℕ) (e : j < i) :
    distance z n j = distance z n i + ((i-j:ℕ):ℝ)*z^2 := by
  rw [distance,distance,Nat.cast_sub e.le]
  ring

theorem Control.advance (c : Control z n (i+1) v) (hz : 0 < z) (low : z ≤ 1/512)
    (h : Window z n) (g : i < n) (hw : 0 < w) : Control z n i (w::v) := by
  have hx := distance_nonneg z g
  have a := h.dist i
  have d := c.part i (by omega)
  have f (D : Finset State) (s k : ℕ) (sub : D ⊆ antidiagonal s)
      (e : #{p ∈ D | ready i p} ≤ k) :
      volume z i (w::v) D ≤ (k:ℝ)*z^2*restricted z (distance z n i) (occupied v) +
        2*z*whole (occupied v) := by
    refine (volume_step hz hw sub e v).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (d _) (by positivity))
      (mul_le_mul_of_nonneg_left (c.full _) (by positivity))
  constructor
  · intro s
    rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1]
    exact (f _ s _ (by rfl) (whole_count s i)).trans
      (whole_step hz low hx (by positivity) (h.full hz low i) _)
  · intro j e s
    rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1,shift_distance z n e]
    exact (f _ s _ (filter_subset ..) (cut_count s i j)).trans
      (restrict_step hz low hx (by positivity) (by rw [← shift_distance z n e];exact h.dist j) _)
  intro b r
  rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1]
  exact (row_step hz hw (point_nn hz _) c.single b r).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left (d _) (sq_nonneg z)) _).trans
      (point_step hz low hx a _))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
