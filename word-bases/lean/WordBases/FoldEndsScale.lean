module
public import WordBases.FoldEndsEven

/-! One square root and one floor locate the last optimum to within a single site. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def rootTerm (z : ℝ) := root 2 (1+2*offset z)
def scale (z : ℝ) := (offset z + rootTerm z)/z^2
def index (z : ℝ) := ⌊scale z⌋₊

theorem offset_le (hz : 0 < z) (low : z ≤ 1/512) : offset z ≤ 1 := by
  unfold offset
  nlinarith

theorem term_spec (z : ℝ) :
    1 ≤ rootTerm z ∧ (rootTerm z)^2=1+2*offset z := by
  have a : 0 ≤ offset z := sq_nonneg _
  obtain ⟨p,q⟩ := root_spec (by decide : 0 < 2) (by positivity : 0 < 1+2*offset z)
  unfold rootTerm
  exact ⟨le_of_sq_le_sq (by linarith) p.le,q⟩

theorem scale_ge (hz : 0 < z) (low : z ≤ 1/512) : 1 ≤ scale z := by
  rw [scale,le_div_iff₀ (pow_pos hz 2)]
  linarith only [(term_spec z).1,show 0 ≤ offset z from sq_nonneg _,pow_le_pow_left₀ hz.le low 2]

theorem index_pos (hz : 0 < z) (low : z ≤ 1/512) : 0 < index z :=
  Nat.le_floor (by rw [Nat.cast_one];exact scale_ge hz low)

theorem odd_test (hz : 0 < z) (low : z ≤ 1/512) (hd : 0 < d) :
    mass z (ends (2*d+1))=peak z (2*d+1) ↔ d ≤ index z := by
  rw [product_test hz low (by omega : 3 ≤ 2*d+1),(odd_halves d).1,(odd_halves d).2,← sq]
  change ((d:ℝ)*z^2-offset z)^2 ≤ 1+2*offset z ↔ d ≤ ⌊scale z⌋₊
  obtain ⟨hp,he⟩ := term_spec z
  have p := scale_ge hz low
  rw [← he,Nat.le_floor_iff (by linarith : 0 ≤ scale z),scale,
    le_div_iff₀ (pow_pos hz 2)]
  constructor
  · intro h
    linarith only [le_of_sq_le_sq h (by linarith : 0 ≤ rootTerm z)]
  intro h
  have u : 0 ≤ rootTerm z+((d:ℝ)*z^2-offset z) := by
    linarith only [hp,offset_le hz low,show 0 ≤ (d:ℝ)*z^2 by positivity]
  nlinarith only [mul_nonneg u (sub_nonneg.mpr h)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
