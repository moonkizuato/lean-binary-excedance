module
public import WordBases.FoldShiftedPayment
public import WordBases.FoldShiftedInterior

/-! The final positive site contributes at most two boundary possibilities with a single mark. An auxiliary credit will handle the first site. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem empty_bound (e : occupied ls=0) (z : ℝ) (i : ℕ) (D : Finset State) :
    SparseEnds.volume z i ls D ≤ 1 := by
  have f : ls=List.replicate ls.length 0 ++ [] := by rw [List.append_nil];exact count_zero e
  have g : SparseEnds.volume z i ls D=SparseEnds.volume z (i+ls.length) [] D := by
    conv_lhs => rw [f]
    simp only [SparseEnds.volume,zeros]
  rw [g]
  exact empty_volume ..

def TailEstimate (B n : ℕ) (z : ℝ) (i j s w : ℕ) (ls : List ℕ) (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → C ≤ 2*z →
    band z i j s (w::ls) + C*band z (i+1) i (s+w) ls + reserve B*debt z s j i ≤
      term (SparseEnds.distance z n j + C + 2*z) (k+1) + fee B (k+1)*z^2

theorem last (p : Fine B n z) (hw : 0 < w) (g : j < i) (e : i+1+ls.length=n)
    (k : occupied ls=0) (s : ℕ) :
    TailEstimate B n z i j s w ls 0 := by
  intro C c _
  have hz := p.pos
  have a := empty_bound k z (i+1) (antidiagonal (s+w))
  have b : band z (i+1) i (s+w) ls ≤ 1 := empty_bound k z (i+1) _
  have u := volume_step (i:=i) hz hw (filter_subset (past j) (antidiagonal s)) (le_refl _) ls
  change band z i j s (w::ls) ≤ slots z s j i * band z (i+1) i (s+w) ls +
    2*z * SparseEnds.volume z (i+1) ls (antidiagonal (s+w)) at u
  have m := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*z)
  have f := mul_le_mul_of_nonneg_left b (slots_nn z s j i)
  have d := mul_le_mul_of_nonneg_right (reserve_le B) (debt_nn z s j i)
  rw [term_one,shift_distance z n g,← slots_debt z s]
  linarith only [u,m,f,d,mul_le_mul_of_nonneg_left b c,
    distance_nonneg z (by omega : i<n),mul_nonneg (fee_nn B 1) (sq_nonneg z)]

theorem without_credit (a : TailEstimate B n z i j s w ls k) (hz : 0 < z) :
    band z i j s (w::ls) + reserve B*debt z s j i ≤
      term (SparseEnds.distance z n j+2*z) (k+1) + fee B (k+1)*z^2 := by
  simpa using a 0 le_rfl (by positivity)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
