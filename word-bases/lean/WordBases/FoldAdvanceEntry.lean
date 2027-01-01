module
public import WordBases.FoldAdvancePoint
public import WordBases.FoldAdvanceBand

/-! The first two sites produce a credit of twice the weight. Together the two ends shift the argument by four times the weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def shifted (n : ℕ) (z : ℝ) := scaled n z+4*z

theorem scaled_le_shifted (n : ℕ) (hz : 0 < z) : scaled n z ≤ shifted n z :=
  le_add_of_nonneg_right (by positivity)

theorem entry_credit (p : Light n z) (hb : 0 < b) (a : i < k)
    (f : k+1+ls.length=n) (e : occupied ls=r) (w : ℕ) :
    strip 1 z k i w (b::ls)+2*z*strip 1 z (k+1) k (w+b) ls ≤
      bound z (shifted n z) r := by
  have hz := p.pos
  have d := credit_bound p r (s:=w) hb a f e (by positivity : 0 ≤ 2*z) le_rfl
  have h := distance_nonneg z (by omega : i < n)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (div_nonneg (debt_nn z w i k) (by norm_num)))
    ((contribution hz).strip_nn ..))).trans (d.trans ?_)
  exact bound_mono (by positivity) (by unfold shifted;linarith only [below_scaled z n i]) z _

theorem entry (p : Light n z) (h : 6 ≤ scaled n z) (hw : 0 < w) (hb : 0 < b)
    (f : i+1+l+1+ls.length=n) (e : occupied ls=r+2) :
    flow z i 0 0 (w::(List.replicate l 0 ++ b::ls)) ≤
      z^2 * (bound z (shifted n z) (r+2)+8*z^2*roof (shifted n z)) := by
  have hz := p.pos
  have a := contribution hz
  have u : 0 < roof (scaled n z) := by linarith only [roof_large h]
  have v := roof_mono (show 0 ≤ scaled n z by linarith only [h]) (scaled_le_shifted n hz)
  have c := entry_credit p hb (by omega : i < i+1+l) f e w
  have d (a₁ b₁ : ℕ) (g : a₁+b₁=w) :
      pointMass 1 z (i+1) a₁ b₁ (List.replicate l 0 ++ b::ls) ≤
        z^2*strip 1 z (i+1+l+1) (i+1+l) (w+b) ls+2*1*z*(2*z^2*roof (scaled n z)) := by
    rw [point_skip,← g]
    exact a.row hb (by positivity) (point_pair p h f e) _ _
  simp only [pointMass,strip,stamp,one_pow,one_mul] at d c
  have nn := band_nn hz (i+1+l+1) (i+1+l) (w+b) ls
  have m : 0 ≤ z^2*band z (i+1+l+1) (i+1+l) (w+b) ls+
      2*1*z*(2*z^2*roof (scaled n z)) := by positivity
  have R := residual_bound (z:=z) m i w (ls:=List.replicate l 0 ++ b::ls)
    (fun q g => d q.1 q.2 (mem_antidiagonal.mp g)) (0,0)
  have g : (0,0) ∈ antidiagonal (0:ℕ) := mem_antidiagonal.mpr rfl
  rw [split_flow z hw g,zero_add,ite_eq_left (by simp [ready] : ready i (0,0)),band_skip]
  linarith only [mul_le_mul_of_nonneg_left R hz.le,mul_le_mul_of_nonneg_left c (sq_nonneg z),
    mul_le_mul_of_nonneg_left v (show 0 ≤ z^4 by positivity)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
