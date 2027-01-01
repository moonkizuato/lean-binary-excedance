module
public import WordBases.FoldAdvanceLower

/-! A maximizing power at the shifted argument still has enough room for the integer construction at the original argument. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem junction_margin (hr : 2 ≤ r) :
    2*((r:ℝ)+1)+3/4 ≤ junction r := by
  induction r, hr using Nat.le_induction with
  | base => rw [junction_two]; norm_num
  | succ r h ih =>
    rw [Nat.cast_succ]
    linarith only [ih,junction_step h]

theorem margin_at_switch (hr : 2 ≤ r) (a : |scaled n z-junction r| < 1/2) :
    2*((r:ℝ)+1) ≤ scaled n z ∧ 6 ≤ scaled n z := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  constructor <;> linarith only [junction_margin hr,(abs_lt.mp a).1,h]

theorem top_rank (p : Light n z) (h : 6 ≤ scaled n z) :
    ∃ k : ℕ, 2 ≤ k ∧ 2*(k:ℝ) ≤ scaled n z ∧
      term (shifted n z) k=envelope (shifted n z) := by
  have e := scaled_le_shifted n p.pos
  have hx : 0 < shifted n z := by linarith only [h,e]
  obtain ⟨top,k,t⟩ := envelope_spec hx.le
  have hk : 2 ≤ k := by
    rcases relevant hx.le ((top 1).trans t.ge) with eq|v
    · subst k
      have a := better_right hx (by decide : 0 < 1)
        (show junction 1 < shifted n z by linarith only [h,e,small_junction.2])
      exact (a.not_ge ((top _).trans t.ge)).elim
    exact v.1
  refine ⟨k,hk,?_,(later _ hk).symm.trans t⟩
  rcases eq_or_lt_of_le hk with rfl|v
  · norm_num
    linarith only [h]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have b : junction m ≤ shifted n z :=
    le_of_not_gt (fun b₀ =>
      (better_left hx (by omega : 0 < m) b₀).not_ge ((top m).trans t.ge))
  rw [Nat.cast_succ]
  unfold shifted at b
  linarith only [p.low,b,junction_margin (by omega : 2 ≤ m)]

theorem equal_envelopes (p : Light n z) (h : 6 ≤ scaled n z) :
    roof (shifted n z)=envelope (shifted n z) := by
  have g : 0 ≤ shifted n z := by linarith only [h,scaled_le_shifted n p.pos]
  obtain ⟨k,_,_,b⟩ := top_rank p h
  exact le_antisymm (roof_le g) (b.ge.trans ((roof_spec g).1 k))

theorem floor_shift (p : Light n z) (h : 6 ≤ scaled n z) :
    (1-5*z^2)*roof (shifted n z) ≤ peak z n/z^2 := by
  obtain ⟨k,hk,e,b⟩ := top_rank p h
  rw [equal_envelopes p h,← b]
  exact lower_shift p hk e

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
