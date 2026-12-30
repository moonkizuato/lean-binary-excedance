module
public import WordBases.FoldQuartetDegree

/-! A second-moment bound for two one-row transitions, with half the cost when the end digit fits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}
variable {E : State → State → Prop} [DecidableRel E] {P : State → Prop} [DecidablePred P]

theorem Channel.square (ch : Channel i E P) (hz : 0 < z) (ha : 0 < a) (l s : ℕ)
    (b : ∀ q, #{p ∈ antidiagonal a | E p q} ≤ d) :
    (∑ q ∈ antidiagonal s, (single z l a E q)^2) ≤
      (d:ℝ)*(2*(z^2*SparseEnds.side z a)) := by
  have c := ch.volume (G := antidiagonal s) (Subset.refl _) a
    (fun p => (SparseEnds.border z l p)^2) (fun p => (SparseEnds.border z l p)^2)
    (fun _ _ => sq_nonneg _) (fun _ _ _ _ _ => le_rfl)
  have u : (∑ p ∈ antidiagonal a, (SparseEnds.border z l p)^2) ≤ z^2*SparseEnds.side z a :=
    row_square hz ha l
  have k : (0:ℝ) ≤ d := Nat.cast_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.trans
    (mul_le_mul_of_nonneg_left u (by norm_num))) k)
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  let G := {p ∈ antidiagonal a | E p q}
  have g := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (SparseEnds.border z l)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at g
  refine g.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast b q

theorem Channel.twice (ch : Channel i E P) (hz : 0 < z) (ha : 0 < a) (l s : ℕ) :
    (∑ q ∈ antidiagonal s, (single z l a E q)^2) ≤
      4*z^2*SparseEnds.side z a := by
  have u := ch.square hz ha l s (d:=2) (fun q => (ch.dst q a).trans
    (by split <;> decide))
  push_cast at u
  linarith only [u]

theorem Channel.once (ch : Channel i E P) (hz : 0 < z) (ha : 0 < a) (l s : ℕ)
    (fit : a ≤ i) :
    (∑ q ∈ antidiagonal s, (single z l a E q)^2) ≤
      2*z^2*SparseEnds.side z a := by
  have b (q : State) : #{p ∈ antidiagonal a | E p q} ≤ 1 := by
    by_cases e : P q
    · rw [filter_false_of_mem]
      · simp
      intro p hp h
      have := mem_antidiagonal.mp hp
      exact (ch.flip h).mp (by unfold ready;omega) e
    exact (ch.dst q a).trans (by simp [e])
  have u := ch.square hz ha l s b
  push_cast at u
  linarith only [u]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
