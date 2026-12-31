module
public import WordBases.FoldFrequencyExact

/-! Integer cells on which the number of complete progressions stays fixed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def cap (k : ℕ) := (27*k^2+17-57*k)/16
def turn (d : ℕ) := d+3*left d+2

theorem le_cap (p : 20001 ≤ k) : n ≤ cap k ↔ 57*k+16*n ≤ 27*k^2+17 := by
  have : 57*k ≤ 27*k^2+17 := by
    nlinarith only [p,Nat.mul_le_mul_left k p]
  unfold cap
  omega

theorem cap_bounds (p : 20001 ≤ k) :
    16*cap k+57*k ≤ 27*k^2+17 ∧ 27*k^2+17 ≤ 16*cap k+57*k+15 := by
  have t := (le_cap (n := cap k) p).mp le_rfl
  have h := (le_cap (n := cap k+1) p).mpr
  omega

theorem cap_increasing (p : 20001 ≤ k) : cap k < cap (k+1) := by
  have := cap_bounds p
  have := cap_bounds (show 20001 ≤ k+1 by omega)
  have e : (k+1)^2=k^2+2*k+1 := by ring
  omega

theorem cell_iff (h : startN ≤ n) (p : 20001 ≤ k) :
    nominalWidth n=k ↔ cap k < n ∧ n ≤ cap (k+1) := by
  rw [← not_le,le_cap p,le_cap (show 20001 ≤ k+1 by omega),← nominal_le h,← nominal_le h]
  omega

theorem current_cell (h : startN ≤ n) :
    cap (nominalWidth n) < n ∧ n ≤ cap (nominalWidth n+1) :=
  (cell_iff h (width_min h)).mp rfl

theorem turn_eq (p : 20002 ≤ d) :
    16*turn d+89*d+loRem d=27*d^2+63 := by
  unfold turn
  have := left_div p
  omega

theorem last_eq (p : 20002 ≤ d) :
    16*last d+57*d+hiRem d=27*d^2+17 := by
  unfold last
  have := right_div p
  omega

theorem remainders (d : ℕ) : loRem d < 48 ∧ hiRem d < 48 := by
  unfold loRem hiRem
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem cell_points (p : 20001 ≤ k) :
    cap k < turn (k+1) ∧ turn (k+1) < last (k+1) ∧ last (k+1) ≤ cap (k+1) ∧
    cap (k+1) ≤ last (k+1)+2 ∧ startN ≤ turn (k+1) := by
  have g : 20002 ≤ k+1 := by omega
  have e : (k+1)^2=k^2+2*k+1 := by ring
  have := turn_eq g
  have := last_eq g
  have := remainders (k+1)
  have := beyond g
  have := cap_bounds p
  have := cap_bounds (show 20001 ≤ k+1 by omega)
  unfold startN
  omega

theorem cap_long (p : 20002 ≤ k) : startN ≤ cap k := by
  have := cap_bounds (show 20001 ≤ k by omega)
  have := beyond p
  unfold startN
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
