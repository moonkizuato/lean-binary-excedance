module
public import WordBases.FoldPeakInduction

/-! The exact finite threshold and its separation from the first spacing transition. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

def critical := root 2 (root 2 3-1)

theorem critical_spec : 0 < critical ∧ P critical = 0 := by
  obtain ⟨p,q⟩ := root_spec (by decide : 0 < 2) (show (0:ℝ)<3 by norm_num)
  obtain ⟨u,v⟩ := root_spec (by decide : 0 < 2) (show 0 < root 2 3-1 by nlinarith)
  refine ⟨u,?_⟩
  unfold critical P
  rw [show (4:ℕ)=2*2 by decide,pow_mul,v]
  linarith

theorem increasing_P {x y : ℝ} (p : 0 < x) (e : x < y) : P x < P y := by
  have q : 0 < y := p.trans e
  apply sub_pos.mp
  rw [show P y-P x=(y-x)*(y+x)*(x^2+y^2+2) by unfold P;ring]
  exact mul_pos (mul_pos (sub_pos.mpr e) (add_pos q p)) (by positivity)

theorem critical_lt (p : 0 < z) : z < critical ↔ P z < 0 := by
  obtain ⟨u,v⟩ := critical_spec
  constructor
  · exact fun e => (increasing_P p e).trans_eq v
  intro e
  rcases lt_trichotomy z critical with f|f|f
  · exact f
  · rw [f,v] at e; exact (lt_irrefl _ e).elim
  exact (not_lt_of_ge (increasing_P u f).le (e.trans_eq v.symm)).elim

theorem critical_le (p : 0 < z) : critical ≤ z ↔ 0 ≤ P z :=
  by simpa only [not_lt] using not_congr (critical_lt p)

theorem critical_eq (p : 0 < z) : P z=0 ↔ z=critical := by
  constructor
  · intro e
    refine le_antisymm (not_lt.mp (fun r => ?_)) ((critical_le p).mpr e.ge)
    exact (increasing_P critical_spec.1 r).ne (critical_spec.2.trans e.symm)
  rintro rfl
  exact critical_spec.2

theorem critical_bracket :
    855599677167352 / (10:ℝ)^15 < critical ∧
    critical < 855599677167353 / (10:ℝ)^15 := by
  constructor
  · exact (critical_lt (by norm_num)).mpr (by norm_num [P])
  by_contra! e
  rcases lt_or_eq_of_le e with f|f
  · have g := (critical_lt (by norm_num)).mp f
    norm_num [P] at g
  have g := (critical_eq (by norm_num)).mpr f
  norm_num [P] at g

theorem separated : threshold 1 < critical ∧ critical < 1 := by
  constructor <;> linarith [first_switch.2,critical_bracket.1,critical_bracket.2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
