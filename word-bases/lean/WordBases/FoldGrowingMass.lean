module
public import WordBases.FoldGrowingStart

/-! A relative error against the full envelope, for every fiber with at least three occupied sites. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Light.global_target (p : Light n z) (hx : 0 ≤ x) (a : x ≤ scaled n z) (r : ℕ) :
    target z x r ≤ max (term (scaled n z) r) (envelope (scaled n z)/2) +
      5*z*envelope (scaled n z) := by
  have v := (roof_mono hx a).trans (roof_le (hx.trans a))
  exact add_le_add (max_le_max (term_le hx a r) (by linarith only [v]))
    (mul_le_mul (p.limit a) v (roof_pos hx).le (by have := p.pos; positivity))

theorem Light.mass_bound (p : Light n z) (a₀ : Lift z α t) (f : ls.length=n)
    (c₀ : occupied ls=r+1) (hr : 2 ≤ r) :
    stamp α ls * mass t ls ≤ z^2 *
      (max (term (scaled n z) r) (envelope (scaled n z)/2) +
      (5+2*α*rowCost α)*z*envelope (scaled n z)) := by
  obtain ⟨i,w,ys,hw,e,rfl⟩ := extract c₀
  simp only [List.length_append,List.length_replicate,List.length_cons] at f
  have d : i+1+ys.length=n := by omega
  have h := scaled_nonneg (by omega : 1 ≤ n) z
  have h₁ := roof_pos h
  have u₀ := rowCost_pos α
  have eh := roof_le h
  have hz := p.pos
  have ha := a₀.ap
  have q (a b : ℕ) := p.point_bound a₀ d (show occupied ys=(r-2)+2 by omega) a b
  have S := a₀.row hw (by positivity) q 0 0
  have u := (strip_bound p a₀ r).1 (s:=0+0+w) (by omega : i < i+1) d e
  have g := u.trans (p.global_target (distance_nonneg z (by omega)) (below_scaled ..) r)
  rw [mass_flow,zeros,zero_add,stamp_skip]
  change pointMass α t i 0 0 (w::ys) ≤ _
  refine S.trans ?_
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg z),
    mul_le_mul_of_nonneg_left eh (show 0 ≤ α*z*rowCost α*z^2 by positivity)]

theorem Light.original (p : Light n z) (f : ls.length=n) (c₀ : occupied ls=r+1)
    (hr : 2 ≤ r) :
    mass z ls ≤ z^2 * (max (term (scaled n z) r) (envelope (scaled n z)/2) +
      17*z*envelope (scaled n z)) := by
  have h : Lift z 1 z := ⟨p.pos,le_rfl,by norm_num,one_mul _⟩
  simpa only [stamp,one_pow,one_mul,show (5:ℝ)+2*1*rowCost 1=17 by norm_num [rowCost]]
    using p.mass_bound h f c₀ hr

theorem Light.half (p : Light n z) (f : ls.length=n) (c₀ : occupied ls=r+1)
    (hr : 2 ≤ r) :
    2^(2*occupied ls)*mass (z/2) ls ≤ z^2 * (max (term (scaled n z) r)
      (envelope (scaled n z)/2) + 77*z*envelope (scaled n z)) := by
  have h : Lift z 2 (z/2) := ⟨half_pos p.pos,by norm_num,le_rfl,by ring⟩
  simpa only [stamp,show (5:ℝ)+2*2*rowCost 2=77 by norm_num [rowCost]]
    using p.mass_bound h f c₀ hr

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
