module
public import WordBases.FoldDiluteSandwich

/-! The same bounded majorant controls every branch and its change in the scaling variable. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem term_capped (hB : 0 < B) (k : ℕ) (hx : 0 ≤ x) (h : x ≤ B) :
    term x k ≤ cushion B x := by
  induction k generalizing x with
  | zero => rw [term_zero];exact cushion_ge hx _
  | succ k ih =>
    let a := x/↑(k+1:ℕ)
    have ha : 0 ≤ a := by unfold a; positivity
    have e : (k:ℝ)*a+a=x := by
      rw [← add_one_mul]
      unfold a
      rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
    have p : 0 ≤ (k:ℝ)*a := by positivity
    have q : (k:ℝ)*a ≤ B := by linarith only [e,h,ha]
    have b : a^k ≤ term ((k:ℝ)*a) k := by
      rcases k with _|k
      · simp [term]
      rw [term,mul_div_cancel_left₀ _ (by positivity)]
    have w := cushion_step hB p ha q
    rw [e] at w
    rw [term,pow_succ']
    exact (mul_le_mul_of_nonneg_left (b.trans (ih p q)) ha).trans
      ((le_add_of_nonneg_right zero_le_one).trans w)

theorem derivative_bound (hB : 0 < B) (k : ℕ) (hx : 0 ≤ x) (h : x ≤ B) :
    (x/↑(k+1:ℕ))^k ≤ ceiling B := by
  refine le_trans ?_ ((term_capped hB k hx h).trans (cushion_le hB hx h))
  rcases k with _|k
  · simp [term]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hx (by positivity) (by push_cast;linarith)) _

theorem term_change (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ B) (r : ℕ) :
    term x r ≤ term y r+ceiling B*|x-y| := by
  have p := ceiling_pos B
  rcases le_or_gt x y with a|a
  · exact (term_le hx a _).trans (le_add_of_nonneg_right (by positivity))
  rcases r with _|k
  · rw [term_zero,term_zero]
    exact le_add_of_nonneg_right (by positivity)
  have u := lt_of_le_of_lt hy a
  have e := weighted (by positivity : 0 < x/↑(k+1:ℕ))
    (by positivity : 0 ≤ y/↑(k+1:ℕ)) k
  have q : ((k:ℝ)+1)*(y/↑(k+1:ℕ)) - k*(x/↑(k+1:ℕ)) = x/↑(k+1:ℕ)-(x-y) := by
    rw [Nat.cast_succ]
    field_simp
    ring
  rw [q] at e
  rw [term,term,pow_succ' _ k, abs_of_pos (sub_pos.mpr a)]
  linarith only [e,mul_le_mul_of_nonneg_right (derivative_bound hB k hx h) (sub_nonneg.mpr a.le)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
