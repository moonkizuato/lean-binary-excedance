module
public import WordBases.FoldQuartetChannel

/-! The loss of an end profile controls all its exterior states. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}
variable {E : State → State → Prop} [DecidableRel E] {P : State → Prop} [DecidablePred P]

theorem entry_nn (hz : 0 < z) (l i a : ℕ) : 0 ≤ entry z l i a :=
  sum_nonneg fun _ _ => ite_nonneg (border_nn hz ..) le_rfl

theorem entry_eq (z : ℝ) (l : ℕ) (e : a ≤ i) : entry z l i a = SparseEnds.frame z l a := by
  refine sum_congr rfl fun p hp => ite_eq_left ?_
  have := mem_antidiagonal.mp hp
  unfold ready
  omega

theorem entry_inside (hz : 0 < z) (ha : 0 < a) (l i : ℕ) :
    entry z l i a ≤ SparseEnds.inside z i a := by
  refine sum_le_sum fun p hp => ?_
  have := border_le hz (show 0 < p.1+p.2 by rwa [mem_antidiagonal.mp hp]) l
  split <;> solve | exact this | exact le_rfl

theorem entry_le (hz : 0 < z) (low : z ≤ 1) (ha : 0 < a) (l i : ℕ) :
    entry z l i a ≤ rate z i :=
  (entry_inside hz ha l i).trans (inside_le hz low ha i)

theorem entry_short (hz : 0 < z) (low : z ≤ 1) (e : i < a) (l : ℕ) :
    z ≤ rate z i - entry z l i a := by
  have g := (entry_inside hz (by omega : 0 < a) l i).trans (inside_short z e)
  rw [rate]
  linarith only [g,mul_le_mul_of_nonneg_left low hz.le]

theorem fringe_cost (hz : 0 < z) (low : z ≤ 1) (ha : 0 < a) (l i : ℕ) :
    fringe z i a ≤ 2*(rate z i - entry z l i a) := by
  rcases le_or_gt a i with g|g
  · have p : fringe z i a=0 := by
      refine sum_eq_zero fun r hr => ite_eq_right ?_
      have := mem_antidiagonal.mp hr
      exact fun e => e.1 (by unfold ready;omega)
    rw [p]
    linarith only [entry_le hz low ha l i]
  have p := fringe_eq z g
  rw [rate]
  linarith only [p,entry_inside hz ha l i,mul_le_mul_of_nonneg_left low hz.le]

theorem single_nn (hz : 0 < z) (l a : ℕ) (q : State) :
    0 ≤ single z l a E q := sum_nonneg fun _ _ => border_nn hz ..

theorem Channel.one (ch : Channel i E P) (hz : 0 < z) (low : z ≤ 1)
    (ha : 0 < a) (l : ℕ) {q : State} (h : ¬P q) :
    single z l a E q ≤ z := by
  have t := ch.dst q a
  rw [ite_eq_right h] at t
  unfold single
  refine le_trans (sum_le_card_nsmul _ _ z ?_) ?_
  · intro p hp
    have e := mem_antidiagonal.mp (mem_filter.mp hp).1
    have f : 0 < p.1+p.2 := by omega
    refine (border_le hz f l).trans ?_
    rw [border_eq z f]
    split
    · exact le_rfl
    nlinarith only [mul_le_mul_of_nonneg_left low hz.le]
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left hz.le (by exact_mod_cast t)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
