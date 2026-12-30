module
public import WordBases.FoldDiluteContinuity

/-! Uniform joint limit for all integers n at least two, including the zero endpoint of the scaling parameter. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem near_regime (hB : x+2 < B) (hz : 0 < z) (hx : 0 ≤ x) (p : z < 1)
    (q : |scaled n z-x| < 1) (e : z < 1/(4*ceiling B)) : Regime B n z := by
  have bp : (0:ℝ)<B := by linarith
  have o := ceiling_pos B
  refine ⟨hz,by exact_mod_cast bp,?_,?_⟩
  · have a := (abs_lt.mp q).2
    unfold scaled at a
    nlinarith only [hB,a,p,hz]
  have a := (lt_div_iff₀ (by positivity : 0<4*ceiling B)).mp e
  linarith only [a]

theorem near_bound (hx : 0 ≤ x) (hB : x+2 < B) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (z : ℝ), 0 < z → z < δ → |scaled n z-x| < δ →
      Regime B n z ∧ cost B*z+ceiling B*|scaled n z-x| < ε := by
  have a := cost_pos B
  have b := ceiling_pos B
  let D := ε/(cost B+ceiling B)
  have hp : 0 < D := by unfold D;positivity
  refine ⟨min 1 (min (1/(4*ceiling B)) D),by positivity,fun n z hz f g => ?_⟩
  obtain ⟨u,m⟩ := lt_min_iff.mp f
  obtain ⟨w,t⟩ := lt_min_iff.mp m
  obtain ⟨v,l⟩ := lt_min_iff.mp g
  refine ⟨near_regime hB hz hx u v w,?_⟩
  have c := (lt_min_iff.mp l).2
  have p : (cost B+ceiling B)*D = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [p,mul_lt_mul_of_pos_left t a,mul_lt_mul_of_pos_left c b]

theorem joint_limit (hx : 0 ≤ x) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (z : ℝ), 2 ≤ n → 0 < z → z < δ →
        |((n:ℝ)-1)*z^2-x| < δ → |peak z n/z^2-envelope x| < ε := by
  intro ε he
  obtain ⟨B,hB⟩ := exists_nat_gt (x+2)
  obtain ⟨δ,p,f⟩ := near_bound hx hB he
  refine ⟨δ,p,fun n z hn hz g q => ?_⟩
  obtain ⟨h,l⟩ := f n z hz g q
  exact lt_of_le_of_lt (comparison h hn hx (by linarith)) l

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
