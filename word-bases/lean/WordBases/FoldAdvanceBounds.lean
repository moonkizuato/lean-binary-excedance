module
public import WordBases.FoldAdvanceExceptions

/-! Square the exceptional count to express the growth condition without asymptotic notation or real square roots. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

variable {M : ℕ}

theorem sqrt_count (r : ℕ) (e : 0 < M) :
    (Nat.sqrt (4*(r+2)*M)+1)^2 ≤ 9*((r+2)*M) := by
  have h : 1 ≤ (r+2)*M := Nat.mul_pos (by omega) e
  have b := Nat.sqrt_le (4*(r+2)*M)
  let a := Nat.sqrt (4*(r+2)*M)
  have q : 4*a ≤ a*a+4 := by
    exact_mod_cast (show 4*(a:ℝ) ≤ (a:ℝ)*a+4 by linarith only [sq_nonneg ((a:ℝ)-2)])
  change a*a ≤ _ at b
  change (a+1)^2 ≤ _
  linarith only [q,h,b]

theorem count_sq (r : ℕ) (e : 0 < M) :
    countBound r M ^ 2 ≤ 32400*(r+2)^5*M := by
  rw [countBound,mul_pow]
  exact (Nat.mul_le_mul_right _ (sqrt_count r e)).trans_eq (by ring)

theorem exceptions_sq (hr : 2 ≤ r) (e : 0 < M) :
    #(exceptions r M)^2 ≤ 32400*(r+2)^5*M :=
  (Nat.pow_le_pow_left (exception_card hr _) _).trans (count_sq r e)

theorem count_mono (h : r ≤ k) (M : ℕ) : countBound r M ≤ countBound k M := by
  have e : r+2 ≤ k+2 := by omega
  have a : Nat.sqrt (4*(r+2)*M) ≤ Nat.sqrt (4*(k+2)*M) :=
    Nat.le_sqrt.mpr ((Nat.sqrt_le _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)))
  exact Nat.mul_le_mul (Nat.add_le_add_right a _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))

def missed (k M : ℕ) := (Icc 2 k).biUnion fun r => exceptions r M

theorem missed_card (k M : ℕ) : #(missed k M) ≤ (k+2)*countBound k M := by
  refine card_biUnion_le.trans ?_
  have a : #(Icc (2:ℕ) k) ≤ k+2 := by rw [Nat.card_Icc];omega
  refine (sum_le_card_nsmul _ _ (countBound k M) ?_).trans ?_
  · intro r f
    obtain ⟨i,j⟩ := mem_Icc.mp f
    exact (exception_card i M).trans (count_mono j M)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ a

theorem missed_sq (k : ℕ) (e : 0 < M) :
    #(missed k M)^2 ≤ 32400*(k+2)^7*M := by
  refine (Nat.pow_le_pow_left (missed_card k M) 2).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (count_sq k e)).trans_eq (by ring)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
