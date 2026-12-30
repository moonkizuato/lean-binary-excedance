module
public import WordBases.FoldShiftedPairs

/-! A threshold for each suffix length. A macroscopic total forces a nonempty link and a macroscopic next suffix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def budget (B k : ℕ) : ℝ := (2*ceiling B)^k / (2*ceiling B)^B

def reserve (B : ℕ) := budget B 0/2

theorem budget_pos (B k : ℕ) : 0 < budget B k := by
  have := ceiling_pos B
  unfold budget
  positivity

theorem budget_step (B k : ℕ) : budget B (k+1)=2*ceiling B*budget B k := by
  rw [budget,budget,pow_succ',mul_div_assoc]

theorem budget_mono (B : ℕ) (e : i ≤ j) : budget B i ≤ budget B j := by
  have a := one_le_ceiling B
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 2*ceiling B) e) (by have := ceiling_pos B; positivity)

theorem budget_cap (g : k ≤ B) : budget B k ≤ 1 := by
  have t : 0 < (2*ceiling B)^B := by have := ceiling_pos B; positivity
  exact (budget_mono B g).trans_eq (div_self t.ne')

theorem reserve_pos (B : ℕ) : 0 < reserve B :=
  half_pos (budget_pos B 0)

theorem reserve_bound (B k : ℕ) : 2*reserve B ≤ budget B k := by
  rw [reserve,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact budget_mono B (Nat.zero_le k)

theorem reserve_le (B : ℕ) : reserve B ≤ 1 := by
  have a := budget_cap (Nat.zero_le B)
  unfold reserve
  linarith

theorem cap_size (B : ℕ) : (B:ℝ) ≤ ceiling B := by
  have p := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) (2*B)
  rw [show (1:ℝ)+1=2 by norm_num] at p
  push_cast at p
  unfold ceiling
  linarith [Nat.cast_nonneg (α:=ℝ) B]

structure Fine (B n : ℕ) (z : ℝ) : Prop extends Small B n z where
  first : 4*z*ceiling B ≤ reserve B
  second : 4*z*ceiling B ≤ reserve B/ceiling B*reserve B

theorem Fine.large (h : Fine B n z)
    (a : x ≤ ceiling B) (b : y ≤ ceiling B)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : budget B (r+1) ≤ x*y+2*z*ceiling B) :
    reserve B/ceiling B ≤ x ∧ budget B r ≤ y := by
  have e := ceiling_pos B
  have g := h.first
  have d := reserve_bound B (r+1)
  have m := mul_le_mul_of_nonneg_left b hx
  have u := mul_le_mul_of_nonneg_right a hy
  refine ⟨(div_le_iff₀ e).mpr (by linarith only [m,g,d,p,reserve_pos B]),?_⟩
  apply le_of_mul_le_mul_left _ e
  rw [budget_step] at p d
  linarith only [u,g,d,p,reserve_pos B]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
