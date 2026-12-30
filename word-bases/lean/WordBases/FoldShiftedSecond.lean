module
public import WordBases.FoldShiftedCritical

/-! The rank-three construction alone gives a one-sided bound at the second switch without the extra smallness tests on suffixes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem second_data (h : secondN ≤ n) :
    3 ≤ n ∧ Switch n 2 (threshold n 2) ∧ Small 7 n (threshold n 2) ∧
      6 < scaled n (threshold n 2) ∧ threshold n 2 < 1/10^13 := by
  have hn : 3 ≤ n := by unfold secondN at h;omega
  have h₂ : 2 ≤ n := by omega
  obtain ⟨g,l,u⟩ := explicit_second h
  have s := g.2 2 (by decide) (by decide)
  have p : 0 < highTest := by norm_num [highTest]
  obtain ⟨a,b⟩ := small_seven h p (by norm_num [highTest])
  have e := (sample_spec p h₂).2
  have t : threshold n 2 < sample highTest n := by
    apply scale_lt h₂ a.pos
    rw [e]
    exact u
  refine ⟨hn,s,a.down s.pos t.le,by linarith,?_⟩
  have k : 7*(10:ℝ)^26+1 ≤ n := by exact_mod_cast h
  by_contra! bad
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^13) bad 2
  have w := mul_le_mul (show 7*(10:ℝ)^26 ≤ n-1 by linarith) v (by norm_num) (by linarith)
  unfold scaled at u
  linarith only [u,w]

theorem second_upper (s : Switch n 2 z) (h : Regime 7 n z)
    (hn : 3 ≤ n) (p : 6 < scaled n z) (low : z ≤ 1/32) :
    scaled n z+4*z-junction 2 ≤ 336*z^2 := by
  have l := lower_bound h (by omega) (by decide : 2 ≤ 3) (by push_cast; linarith)
  have u := three_upper s.pos low hn s.left
  let y := scaled n z+4*z
  have a : 6 < y := by unfold y;linarith only [s.pos,p]
  have b : (4:ℝ)/3 ≤ y^2/27 := by nlinarith only [a]
  have d : term y 3-term y 2 = y^2/27*(y-junction 2) := by
    rw [junction_two,term,term]
    push_cast
    ring
  have e : errorLower 7 3=448 := by norm_num [errorLower]
  rw [e] at l
  change y-junction 2 ≤ _
  rcases le_or_gt y (junction 2) with t|t
  · linarith only [sq_nonneg z,t]
  change term y 3 ≤ _ at l
  change _ ≤ term y 2 at u
  linarith only [u,l,d,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr t.le)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
