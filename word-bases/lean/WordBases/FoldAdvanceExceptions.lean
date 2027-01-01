module
public import WordBases.FoldAdvanceWindow

/-! Count the exceptional lengths by summing over nearby squares. The bound holds even when the certified range is empty. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

variable {M : ℕ}

theorem square_limit (hr : 2 ≤ r) (h : n ∈ bandAt r j M) :
    j ≤ Nat.sqrt (4*(r+2)*M) := by
  obtain ⟨a,b,c⟩ := mem_band.mp h
  have t : (n:ℝ) ≤ M := by exact_mod_cast b
  have g := length_span a
  unfold span at g
  have q := (abs_le.mp c).1
  unfold buffer at q
  have hp : 0 < r := by omega
  have p := mul_le_mul_of_nonneg_right (by linarith only [t] : (n:ℝ)-1 ≤ M)
    (junction_pos hp).le
  have y := mul_le_mul_of_nonneg_right (junction_high hp) (Nat.cast_nonneg (α:=ℝ) M)
  have u : (j:ℝ)*(j:ℝ) ≤ 4*((r:ℝ)+2)*M := by
    linarith only [q,t,p,y,g,show 0 ≤ ((r:ℝ)+2)^3 by positivity,
      show 0 ≤ (r:ℝ)*M by positivity,Nat.cast_nonneg (α:=ℝ) M]
  rw [Nat.le_sqrt]
  exact_mod_cast u

theorem cover (hr : 2 ≤ r) (M : ℕ) :
    exceptions r M ⊆ (range (Nat.sqrt (4*(r+2)*M)+1)).biUnion (fun j => bandAt r j M) := by
  intro n p
  obtain ⟨a,b,h⟩ := mem_exceptions.mp p
  unfold Separated at h
  push Not at h
  obtain ⟨j,w⟩ := h
  have g := mem_band.mpr ⟨a,b,w⟩
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (square_limit hr g)),g⟩

def countBound (r M : ℕ) := (Nat.sqrt (4*(r+2)*M)+1)*(60*(r+2)^2)

theorem exception_card (hr : 2 ≤ r) (M : ℕ) :
    #(exceptions r M) ≤ countBound r M := by
  refine (card_le_card (cover hr M)).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ (fun j _ => band_card hr j M)).trans ?_
  rw [card_range,smul_eq_mul]
  exact le_rfl

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
