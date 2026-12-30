module
public import WordBases.FoldDiluteLimit

/-! The successive crossing points increase strictly. The first crossing uses the exceptional two-site branch. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def junction (r : ℕ) : ℝ :=
  if r=1 then 2+2*root 2 3 else (↑(r+1:ℕ):ℝ)^(r+1)/(r:ℝ)^r

theorem junction_one : junction 1 = 2+2*root 2 3 := by simp [junction]

theorem junction_two : junction 2 = 27/4 := by norm_num [junction]

theorem small_junction : 5 < junction 1 ∧ junction 1 < 6 := by
  rw [junction_one]
  obtain ⟨p,e⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ)<3)
  constructor <;> nlinarith

theorem junction_formula (hr : 2 ≤ r) :
    junction r = (↑(r+1:ℕ):ℝ)^(r+1)/(r:ℝ)^r := by
  rw [junction,ite_eq_right (by omega)]

theorem band_increasing (hr : 2 ≤ r) : junction r < junction (r+1) := by
  have p : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have q := weighted (show 0 < ((r:ℝ)+1)^2 by positivity)
    (show 0 ≤ (r:ℝ)*(r+2) by positivity) r
  rw [show ((r:ℝ)+1)*(r*(r+2)) - r*(↑r+1)^2 = r*(r+1:ℝ) by ring,mul_pow] at q
  have a := mul_lt_mul_of_pos_right (show (r:ℝ)+1 < r+2 by linarith)
    (show 0 < (r:ℝ)^(r+1)*(r+2)^(r+1) by positivity)
  have b := lt_of_le_of_lt (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (r:ℝ)+1)) a
  rw [junction_formula hr,junction_formula (by omega : 2 ≤ r+1)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  apply lt_of_mul_lt_mul_left _ p.le
  push_cast
  rw [show (r:ℝ)+1+1=r+2 by ring]
  rw [← pow_mul, Nat.mul_comm 2,mul_two,pow_add] at b
  simp only [pow_succ] at b ⊢
  linarith only [b]

theorem junction_lt (hr : 0 < r) : junction r < junction (r+1) := by
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with e|l
  · subst r
    rw [junction_two]
    linarith [small_junction.2]
  exact band_increasing l

theorem junction_mono (hr : 0 < r) (e : r < k) : junction r < junction k := by
  induction k, e using Nat.le_induction with
  | base => exact junction_lt hr
  | succ k p ih => exact ih.trans (junction_lt (by omega))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
