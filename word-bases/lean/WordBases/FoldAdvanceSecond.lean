module
public import WordBases.FoldAdvanceMesh
public import WordBases.FoldQuartetSeries

/-! For the second transition the shift of four times the squared mesh coordinate is strictly between 65 and 66. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem large_second (e : 675000001 ≤ n) : size 2 ≤ n := by
  norm_num [size]
  omega

theorem second_sample (e : 675000001 ≤ n) :
    0 < sample (junction 2) n ∧ sample (junction 2) n ≤ 1/10000 ∧
      forecast n 2*sample (junction 2) n=27/4 := by
  obtain ⟨h,t⟩ := sample_spec (junction_pos (by decide : 0 < 2)) (size_two (large_second e))
  have q := FourSite.in_zone e h (by rw [t];norm_num [FourSite.leftX,junction_two]) t.le
  refine ⟨h,by have l := q.low; norm_num at l;exact l,?_⟩
  rw [forecast,mul_assoc,← sq,← scaled,t,junction_two]

theorem delta_range (e : 675000001 ≤ n) :
    121/100*sample (junction 2) n < travel n 2-2 ∧
    travel n 2-2 ≤ 11/9*sample (junction 2) n := by
  obtain ⟨h,t,_⟩ := second_sample e
  obtain ⟨a,b⟩ := abs_le.mp (FourSite.second_series e)
  unfold FourSite.refWt at a b
  have u := mul_le_mul_of_nonneg_right t h.le
  have v := mul_le_mul_of_nonneg_right t (sq_nonneg (sample (junction 2) n))
  constructor <;> linarith only [a,b,u,v,h,sq_nonneg (sample (junction 2) n)]

theorem mesh_second (e : 675000001 ≤ n) :
    65 < 27*((n:ℝ)-1)-4*(actual n 2+2)^2 ∧
      27*((n:ℝ)-1)-4*(actual n 2+2)^2 < 66 := by
  have p := forecast_pos (size_two (large_second e)) (by decide : 0 < 2)
  obtain ⟨h,t,c⟩ := second_sample e
  obtain ⟨a,b⟩ := delta_range e
  have x : 0 < travel n 2-2 := by linarith only [a,h]
  have y : travel n 2-2 ≤ 1/100 := by linarith only [b,t]
  have u := mul_lt_mul_of_pos_left a p
  have v := mul_le_mul_of_nonneg_left b p.le
  have d := forecast_sq (size_two (large_second e)) (by decide : 0 < 2)
  rw [junction_two] at d
  have g : actual n 2+2=forecast n 2-(travel n 2-2) := by
    unfold actual forecast travel
    ring
  rw [g]
  constructor
  · linarith only [u,c,d,pow_le_pow_left₀ x.le y 2]
  linarith only [v,c,d,pow_pos x 2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
