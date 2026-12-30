module
public import WordBases.FoldPeakTriples

/-! The four possible aligned suffixes at displacement three. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem initial (z : ℝ) (i : ℕ) (v : List ℕ) :
    flow z i i i v = flow z 0 0 0 v := by
  simpa using translate z i 0 0 0 v

theorem competitor (z : ℝ) : Spacing.mass z [3,0,3] = 2*z^2+2*z^4 := by
  rw [mass_flow]
  norm_num [flow_cons,sum_range_succ,flow_nil,exitWeight,fits,inc]
  ring

theorem gap_three (z : ℝ) : A z 3 - Spacing.mass z [3,0,3] = z^2 * P z := by
  rw [competitor,P]
  simp only [A]
  ring

theorem rival (h : Zone z) (eq : flow z i i i [3,x,y] = A z 3) :
    P z = 0 ∧ [3,x,y] = [3,0,3] := by
  rw [initial] at eq
  have s : x+y=3 := by
    by_contra g
    rw [flow_invalid z _ _ _ _ (by simp;omega)] at eq
    exact (positive h.pos 3).ne eq
  have g : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases g with rfl|rfl|rfl|rfl
  · rw [show y=3 by omega,← mass_flow] at eq
    have f := gap_three z
    rw [eq,sub_self] at f
    exact ⟨(mul_eq_zero.mp f.symm).resolve_left (pow_pos h.pos 2).ne',by rw [show y=3 by omega]⟩
  · have f : flow z 0 0 0 [3,1,2] = 2*z^5 := by
      norm_num [flow_cons,sum_range_succ,flow_nil,exitWeight,fits,inc]
      ring
    rw [show y=2 by omega,f] at eq
    have u : z^3 ≤ 1 := pow_le_one₀ h.pos.le h.upper
    linarith [h.short_lt,h.start.2.2.1,mul_le_mul_of_nonneg_left u (sq_nonneg z)]
  · have f : flow z 0 0 0 [3,2,1] = 2*z^2*z*(1+z) := by
      norm_num [flow_cons,sum_range_succ,flow_nil,exitWeight,fits,inc]
      ring
    rw [show y=1 by omega,f] at eq
    exact (h.start.2.2.2.ne eq).elim
  have f : flow z 0 0 0 [3,3,0] = 2*z^2 := by
    norm_num [flow_cons,sum_range_succ,flow_nil,exitWeight,fits,inc]
    ring
  rw [show y=0 by omega,f] at eq
  exact ((h.short_lt.trans h.start.2.2.1).ne eq).elim

theorem three_three (h : Zone z) (x y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+3) : Here z i a b [w,x,y] := by
  have s := mul_le_mul_of_nonneg_left (before_last h x y (le_refl (i+1))) (sq_nonneg z)
  have u : out z i a 3 [x,y] ≤ z^2 := far_tail h x y (by omega) (by omega)
  have r : out z i b 3 [x,y] ≤ z^2 := far_tail h x y (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [split_three z _ (hab.trans hb) hb e]
    have f := gap_three z
    rw [competitor] at f
    change _ ≤ A z 3
    linarith [mul_nonneg (sq_nonneg z) h.poly]
  · intro p _ _
    rw [split_three z _ (hab.trans hb) hb e]
    apply h.save_three.2.2.2.2.down h.pos
    have g := (pair h x y).out_zero (d:=3) h p.le (by simp;omega) (by omega)
    linarith
  intro ea eb eq
  rw [ea,eb,show w=3 by omega] at eq
  rw [show w=3 by omega]
  exact Or.inr (rival h eq)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
