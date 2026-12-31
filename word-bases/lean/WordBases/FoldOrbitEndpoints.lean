module
public import WordBases.FoldOrbitLattice

/-! Integer tests for the two endpoint coordinates. The constants give exact predicates at every length from the support theorem. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def width (n : ℕ) (z : ℝ) := (n:ℝ)-3*cut n z

theorem width_eq (n : ℕ) (z : ℝ) : width n z=2/z+3*offset n z := by
  unfold width cut axis
  ring

theorem width_large (h : Zone n z) : 20000 < width n z := by
  rw [width_eq,show (2:ℝ)/z=2*(1/z) by ring]
  linarith only [(offset_bounds h).1,reciprocal h]

theorem width_nominal (h : startN ≤ n) :
    -1 < residual n 57 17 (width n (nominal n)) ∧ residual n 57 17 (width n (nominal n)) < 0 := by
  have t := nominal_fine h
  have k : width n (nominal n)=2/nominal n+19/18+3*(offset n (nominal n)-19/54) := by
    rw [width_eq];ring
  rw [k]
  apply shift_residue (u:=64/243) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith only [t,pow_pos (nominal_small h).1 2]

theorem width_actual (h : startN ≤ n) :
    -1 < residual n 89 31 (width n (threshold n 2)) ∧
    residual n 89 31 (width n (threshold n 2)) < 0 := by
  have k : width n (threshold n 2)=2/nominal n+89/54+
      (2*lag n+3*offset n (threshold n 2)-89/54) := by
    rw [width_eq,lag];ring
  rw [k]
  exact shift_residue (u:=392/729) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (actual_fine h)

theorem nominal_test (h : startN ≤ n) (d : ℕ) :
    width n (nominal n) < (d:ℝ) ↔ 57*d+16*n ≤ 27*d^2+17 := by
  apply lattice _ (width_nominal h)
  norm_num
  linarith only [width_large (nominal_spec h).1]

theorem actual_test (h : startN ≤ n) (d : ℕ) :
    width n (threshold n 2) < (d:ℝ) ↔ 89*d+16*n ≤ 27*d^2+31 := by
  apply lattice _ (width_actual h)
  norm_num
  linarith only [width_large (second h).2.1]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
