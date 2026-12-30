module
public import WordBases.FoldEndsCutoff

/-! An explicit bounded remainder in the first two terms of the transition length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def approximation (z : ℝ) := (2+2*root 2 3)/z^2 - (4+4*root 2 3/3)/z

theorem term_error (hz : 0 < z) (low : z ≤ 1/512) :
    let r : ℝ := root 2 3
    let delta := rootTerm z - r*(1-2*z/3)
    0 < delta ∧ delta < z^2/3 := by
  obtain ⟨p,e⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ)<3)
  obtain ⟨u,g⟩ := term_spec z
  have f : (3:ℝ)/2 < root 2 3 := by nlinarith
  have a : 1 < root 2 3*(1-2*z/3) :=
    lt_trans (by norm_num : (1:ℝ) < (3/2)*(3/4))
      (mul_lt_mul_of_le_of_lt_of_pos_of_nonneg f.le (by linarith : (3:ℝ)/4 < 1-2*z/3)
        (by norm_num) (by linarith))
  have q : (rootTerm z-root 2 3*(1-2*z/3))*(rootTerm z+root 2 3*(1-2*z/3))=2*z^2/3 := by
    rw [offset] at g
    linarith only [g,congrArg (fun x => x*(1-2*z/3)^2) e]
  dsimp
  have s : 0 < rootTerm z-root 2 3*(1-2*z/3) := by
    apply pos_of_mul_pos_left (show 0 < (_ : ℝ) by rw [q];positivity) (by linarith)
  have lower : 2 < rootTerm z+root 2 3*(1-2*z/3) := by linarith
  exact ⟨s,by linarith only [q,mul_lt_mul_of_pos_left lower s]⟩

theorem cutoff_rounding (hz : 0 < z) (low : z ≤ 1/512) :
    2*scale z-1 < (cutoff z:ℝ) ∧ (cutoff z:ℝ) ≤ 2*scale z+2 := by
  obtain ⟨a,b⟩ := cutoff_range z
  have p : 2*(index z:ℝ)+1 ≤ cutoff z := by exact_mod_cast a
  have q : (cutoff z:ℝ) ≤ 2*(index z:ℝ)+2 := by exact_mod_cast b
  have f : (index z:ℝ) ≤ scale z := Nat.floor_le (by linarith [scale_ge hz low])
  have g : scale z < (index z:ℝ)+1 := Nat.lt_floor_add_one _
  constructor <;> linarith

theorem cutoff_estimate (hz : 0 < z) (low : z ≤ 1/512) :
    approximation z + 1 < (cutoff z:ℝ) ∧ (cutoff z:ℝ) < approximation z + 14/3 := by
  obtain ⟨a,b⟩ := term_error hz low
  obtain ⟨p,q⟩ := cutoff_rounding hz low
  have h : (2*scale z-approximation z-2)*z^2 =
      2*(rootTerm z-root 2 3*(1-2*z/3)) := by
    unfold scale approximation offset
    field_simp
    ring
  have r : 0 < 2*scale z-approximation z-2 :=
    pos_of_mul_pos_left (by rw [h];linarith) (sq_nonneg z)
  have s : 2*scale z-approximation z-2 < 2/3 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hz 2)).mp
    rw [h]
    linarith
  constructor <;> linarith

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
