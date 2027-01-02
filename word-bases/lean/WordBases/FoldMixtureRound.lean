module
public import WordBases.FoldMixtureInterval

/-! The leading term is corrected in units of the count. The rule may resolve every half tie separately. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def trend (n : ℕ) : ℝ := 62/27*forecast n 2-155000

def Near (dft : ℕ → ℝ) (pred : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 675000001 ≤ n → |(pred n:ℝ)-(trend n+dft n)| ≤ 1/2

def rounded (dft : ℕ → ℝ) (n : ℕ) : ℤ := ⌊trend n+dft n+1/2⌋

theorem rounded_near (dft : ℕ → ℝ) : Near dft (rounded dft) := by
  intro n _
  let x := trend n+dft n+1/2
  have a : (rounded dft n:ℝ) ≤ x := Int.floor_le _
  have b : x < (rounded dft n:ℝ)+1 := Int.lt_floor_add_one _
  unfold x at a b
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem trend_error (n : ℕ) :
    discrepancy n=27*((count3 n:ℝ)-trend n) := by
  unfold trend discrepancy
  ring

theorem hit_necessary (q : Near dft pred) (h : 675000001 ≤ n) (a : pred n=count3 n) :
    |discrepancy n-27*dft n| ≤ 27/2 := by
  have d := abs_le.mp (q n h)
  rw [a,Int.cast_natCast] at d
  rw [trend_error,abs_le]
  constructor <;> linarith only [d]

theorem hit_sufficient (q : Near dft pred) (h : 675000001 ≤ n)
    (a : |discrepancy n-27*dft n| < 27/2) : pred n = count3 n := by
  have d := abs_le.mp (q n h)
  rw [trend_error,abs_lt] at a
  have l : (pred n:ℝ) < (count3 n:ℝ)+1 := by linarith only [a,d]
  have r : (count3 n:ℝ) < (pred n:ℝ)+1 := by linarith only [a,d]
  have p : pred n < (count3 n:ℤ)+1 := by exact_mod_cast l
  have v : (count3 n:ℤ) < pred n+1 := by exact_mod_cast r
  omega

theorem shift_rule (q : Near dft pred) (w : ℤ) :
    Near (fun n => dft n+(w:ℝ)) (fun n => pred n+w) := by
  intro n hn
  simp only [Int.cast_add]
  rw [show (pred n:ℝ)+w-(trend n+(dft n+w))=(pred n:ℝ)-(trend n+dft n) by ring]
  exact q n hn

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
