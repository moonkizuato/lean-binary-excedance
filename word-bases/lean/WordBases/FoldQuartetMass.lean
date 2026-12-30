module
public import WordBases.FoldQuartetInterior

/-! Exact mass for every triple of positive integer gaps. The second summand accounts for both orientations of the two consecutive single-row choices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def score (z : ℝ) (a b c : ℕ) :=
  rate z a*((b:ℝ)*z^2)*rate z c + 2*z^2*bonus z a c

theorem exact_mass (z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    mass z (word a b c) = z^2*score z a b c := by
  rw [word,mass_flow,flow_transfer z _ _ _ _ ha,zero_add,zero_add]
  calc
    _ = ∑ p ∈ antidiagonal a,
        (SparseEnds.border z 0 p*(z^2*((b:ℝ)*z^2)*rate z c) +
        z^2*(SparseEnds.border z 0 p*(rim z c p.1+rim z c p.2))) := by
      refine sum_congr rfl fun p h => ?_
      rw [skip _ _ _ _ _ ha,zero_add,interior_eq z hb hc h,SparseEnds.border]
      ring
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,border_sum z ha,cross_sum z ha,inner_eq z ha hc,score]
      ring

theorem lower_score (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : n=a+b+c+1) :
    score z a b c ≤ peak z n/z^2 := by
  rw [le_div_iff₀ (pow_pos hz 2),mul_comm,← exact_mass z ha hb hc]
  exact (peak_spec hz n).2.1 _ ((word_length ha hb hc).trans e.symm)

theorem balanced_score (z : ℝ) (a b : ℕ) :
    score z a b a = (rate z a)^2*((b:ℝ)*z^2)+
      2*z^2*(2+((a:ℝ)-1)*z^2) := by
  rw [score,bonus,min_self,ite_eq_left rfl]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
