module
public import WordBases.FoldDiluteWinners

/-! A uniform gap separates the maximizing branches from every other index. Hence the limiting support counts hold for genuine finite optimizers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

theorem finite_gap (hx : 0 ≤ x) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ r : ℕ, r < m → branch x r=envelope x ∨ branch x r+η ≤ envelope x := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,le_rfl,fun r p => (Nat.not_lt_zero _ p).elim⟩
  | succ m ih =>
    obtain ⟨u,p,q,f⟩ := ih
    rcases lt_or_eq_of_le ((envelope_spec hx).1 m) with a|a
    · refine ⟨min u (envelope x-branch x m),lt_min p (sub_pos.mpr a),
        (min_le_left ..).trans q,fun r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with t|rfl
      · exact (f r t).imp_right (fun b => (add_le_add_right (min_le_left ..) _).trans b)
      exact Or.inr (by linarith only [min_le_right u (envelope x-branch x r)])
    refine ⟨u,p,q,fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with t|rfl
    · exact f r t
    exact Or.inl a

theorem separated (hx : 0 ≤ x) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℕ, branch x r=envelope x ∨ branch x r+η ≤ envelope x := by
  obtain ⟨m,g⟩ := exists_nat_gt x
  obtain ⟨η,p,q,f⟩ := finite_gap hx (m+2)
  refine ⟨η,p,fun r => ?_⟩
  rcases lt_or_ge r (m+2) with e|e
  · exact f r e
  have h := tail_le hx (g.le.trans (Nat.cast_le.mpr (by omega : m ≤ r)))
  rw [later x (by omega : 2 ≤ r)]
  exact Or.inr (by linarith only [h,q,hx,(envelope_formula hx).1])

theorem support_stable (hx : 0 ≤ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (z : ℝ), 2 ≤ n → 0 < z → z < δ →
      |scaled n z-x| < δ → ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n →
      ∃ r : ℕ, occupied ls=r+1 ∧ branch x r=envelope x := by
  obtain ⟨η,hη,f⟩ := separated hx
  obtain ⟨B,hB⟩ := exists_nat_gt (x+2)
  obtain ⟨δ,p,q⟩ := near_bound hx hB (show 0 < η/2 by positivity)
  refine ⟨δ,p,fun n z hn hz u v ls g e => ?_⟩
  obtain ⟨h,b⟩ := q n z hz u v
  obtain ⟨r,_,m,a⟩ := active h hn g e
  refine ⟨r,m,?_⟩
  have t := scaled_nonneg (by omega : 1 ≤ n) z
  have c := envelope_change h.bound hx t (by linarith)
  rw [abs_sub_comm] at c
  have d := branch_change h.bound t hx (scaled_le h) r
  exact (f r).resolve_right (fun w => by
    linarith only [b,a,c,d,w,mul_pos (cost_pos B) hz])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
