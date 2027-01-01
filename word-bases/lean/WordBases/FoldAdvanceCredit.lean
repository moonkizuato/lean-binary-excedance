module
public import WordBases.FoldAdvanceMajorant

/-! Attach the first boundary contribution to the next band. A small first link leaves enough room to absorb the contribution outright. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def Credit (n : ℕ) (z : ℝ) (m : ℕ) : Prop :=
  ∀ {i j s w : ℕ} {ls : List ℕ} {C : ℝ}, 0 < w → j < i → i+1+ls.length=n →
    occupied ls=m → 0 ≤ C → C ≤ 2*z →
    strip 1 z i j s (w::ls) + (debt z s j i/4+C) * strip 1 z (i+1) i (s+w) ls ≤
      bound z (SparseEnds.distance z n j+C+2*z) m

theorem last_credit (hz : 0 < z) (n : ℕ) : Credit n z 0 := by
  intro i j s w ls C hw g f e hc _
  have a := (contribution hz).single hw g.le s ls
  have x := distance_nonneg z (by omega : i < n)
  have b := strip_empty e 1 z (i+1) i (s+w)
  have c := strip_empty e 1 z (i+1) j (s+w)
  unfold bound
  rw [Nat.cast_zero,mul_zero,zero_mul,zero_mul,add_zero,term_one]
  refine le_trans ?_ (le_max_left ..)
  linarith only [a,shift_distance z n g,x,slots_debt z s j i,debt_nn z s j i,
    mul_le_mul_of_nonneg_left c hz.le,mul_le_mul_of_nonneg_left b hc,
    mul_le_mul_of_nonneg_left b (slots_nn z s j i),
    mul_le_mul_of_nonneg_left b (debt_nn z s j i)]

theorem smaller (p : Light n z) (hx : 0 ≤ x) (hc : 0 ≤ C) (d : C ≤ 2*z)
    (f : A ≤ L*W+4*z*R) (g : R ≤ 2*roof x) (b : W ≤ 2*roof x)
    (m₀ : (L+D/4)*W ≤ 3/8*roof x) (m : ℕ) :
    A+(D/4+C)*W ≤ bound z (x+C+2*z) m := by
  have h := roof_pos hx
  have hz := p.pos
  refine le_trans ?_ ((half_le hx z m).trans (bound_mono hx (by linarith only [hz,hc]) z m))
  linarith only [f,m₀,mul_le_mul_of_nonneg_left g hz.le,
    mul_le_mul_of_nonneg_left b hc,mul_le_mul_of_nonneg_right d h.le,
    mul_le_mul_of_nonneg_right p.low h.le,h]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
