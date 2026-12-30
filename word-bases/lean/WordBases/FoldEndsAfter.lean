module
public import WordBases.FoldEndsWindow

/-! The two outer marks cannot regain the maximum once the central competitor catches them. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem half_bound (hz : 0 < z) (low : z ≤ 1) (hn : 3 ≤ n) :
    ((n:ℝ)-1)*z^2/2 ≤ rate z (lower n) := by
  have p : (n:ℝ) ≤ 2*(lower n:ℝ)+2 := by
    exact_mod_cast (by unfold lower;omega : n ≤ 2*lower n+2)
  rw [rate]
  linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg z),
    mul_le_mul_of_nonneg_right low hz.le,hz]

theorem beyond (hz : 0 < z) (low : z ≤ 1) (hn : 3 ≤ n)
    (h : 11/2 ≤ ((n:ℝ)-1)*z^2) : side z n < splitValue z n := by
  have u := half_bound hz low hn
  have g : 0 ≤ ((n:ℝ)-1)*z^2/2 := by linarith
  have e := u.trans (rate_le hz (halves hn).2.2.2.1)
  rw [splitValue]
  apply lt_of_lt_of_le _ (mul_le_mul u e g (g.trans u))
  rw [side]
  linarith only [sq_nonneg (((n:ℝ)-1)*z^2-11/2),h]

theorem inside_window (hz : 0 < z) (low : z ≤ 1) (hn : 3 ≤ n)
    (u : splitValue z n ≤ side z n) : Window z n := by
  exact le_of_not_gt (fun h => (beyond hz low hn h.le).not_ge u)

theorem gain_step (z : ℝ) (hn : 3 ≤ n) :
    splitValue z (n+1) - side z (n+1) =
    splitValue z n - side z n + z^2*(rate z (higher n)-1) := by
  have h : lower (n+1)=higher n := by unfold lower higher;omega
  have e : higher (n+1)=lower n+1 := by unfold lower higher;omega
  rw [splitValue,splitValue,h,e]
  simp only [rate,side,Nat.cast_add,Nat.cast_one]
  ring

theorem next (hz : 0 < z) (hn : 3 ≤ n) (h : side z n ≤ splitValue z n) :
    side z (n+1) < splitValue z (n+1) := by
  obtain ⟨l,r,_,e,_⟩ := halves hn
  have p : 1 < rate z (higher n) := by
    by_contra! a
    have f := mul_le_mul ((rate_le hz e).trans a) a (rate_pos hz r).le (by norm_num)
    rw [splitValue] at h
    linarith [side_two z (by omega : 0 < n)]
  rw [← sub_pos,gain_step z hn]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h) (mul_pos (pow_pos hz 2) (sub_pos.mpr p))

theorem afterwards (hz : 0 < z) (hn : 3 ≤ n) (h : side z n ≤ splitValue z n)
    (e : n < k) : side z k < splitValue z k := by
  induction k, e using Nat.le_induction with
  | base => exact next hz hn h
  | succ k _ ih => exact next hz (by omega) ih.le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
