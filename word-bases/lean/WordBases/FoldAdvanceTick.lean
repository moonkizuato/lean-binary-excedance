module
public import WordBases.FoldAdvanceSquares

/-! Compute the nominal mesh index with one integer square root. The quotient is taken before extracting the root. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def tick (n r : ℕ) := Nat.sqrt ((n-1)*(r+1)^(r+1)/r^r)

theorem tick_test (hr : 2 ≤ r) (hn : 2 ≤ n) (j : ℕ) :
    j ≤ tick n r ↔ (j:ℝ)^2 ≤ ((n:ℝ)-1)*junction r := by
  have hp : 0 < r := by omega
  have hz : (0:ℝ) < r := by exact_mod_cast hp
  have g : (j:ℝ)*j*r^r ≤ ((n:ℝ)-1)*((r:ℝ)+1)^(r+1) ↔
      j*j*r^r ≤ (n-1)*(r+1)^(r+1) := by
    rw [← Nat.cast_le (α:=ℝ) (m:=j*j*r^r)]
    push_cast [show 1 ≤ n by omega]
    rfl
  rw [tick,Nat.le_sqrt,Nat.le_div_iff_mul_le (by positivity),junction_formula hr,
    Nat.cast_succ,← mul_div_assoc,le_div_iff₀ (by positivity),sq]
  exact g.symm

theorem tick_band (hr : 2 ≤ r) (hn : 2 ≤ n) :
    (tick n r:ℝ)^2 ≤ ((n:ℝ)-1)*junction r ∧
      ((n:ℝ)-1)*junction r < ((tick n r:ℝ)+1)^2 := by
  have h := not_le.mp (mt (tick_test hr hn (tick n r+1)).mpr (by omega))
  rw [Nat.cast_succ] at h
  exact ⟨(tick_test hr hn _).mp le_rfl,h⟩

theorem tick_large (hr : 2 ≤ r) (e : size r ≤ n) :
    4 ≤ tick n r := by
  have a := (size_mono hr).trans e
  norm_num [size] at a
  have b : (2097153:ℝ) ≤ n := by exact_mod_cast a
  rw [tick_test hr (size_two e)]
  norm_num
  have h := junction_min (by omega : 0 < r)
  linarith only [h,b,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h.le)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
