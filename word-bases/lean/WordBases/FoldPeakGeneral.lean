module
public import WordBases.FoldPeakThree

/-! For at least four sites every split other than displacement two loses strictly. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem half (h : Bound z v) (hz : Zone z) (ha : a ≤ i) (hb : b ≤ i)
    (hw : 0 < w) (hv : 3 ≤ v.length) :
    2*piece z i a b v w 0 < A z (v.length+1) := by
  by_cases g : i < a+w
  · rcases eq_or_lt_of_le (show i+1 ≤ a+w by omega) with p|p
    · rw [left_price z _ _ ha g,← mul_assoc]
      exact (h.ready.save (by omega) (by omega) (by omega)).2
    have e := h.outer (w:=w) hz hb (Or.inl (show i+2 ≤ a+w by omega)) hw
    rw [cap_le z (by omega),D_eq z (by omega)] at e
    have f : A z (v.length+1) = z^2*(A z v.length+2*A z (v.length+1-2)) := by
      obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ v.length by omega)
      rw [r,show n+1+1-2=n by omega]
      rw [A]
    rw [f]
    linarith [mul_pos (pow_pos hz.pos 2) (positive hz.pos v.length)]
  rw [invalid z _ (by unfold fits;omega),mul_zero]
  exact positive hz.pos _

theorem zero_strict (h : Bound z v) (hz : Zone z) (ha : a ≤ i) (hb : b ≤ i)
    (hv : 3 ≤ v.length) :
    flow z i a b (0::v) < A z (v.length+1) := by
  rw [flow_zero]
  refine (h.ready.le (by omega) (by omega)).trans_lt ?_
  have p := hz.strict_step (v.length-1)
  rw [show v.length-1+1=v.length by omega,show v.length-1+2=v.length+1 by omega,
    D_eq z (by omega),D_eq z (by omega)] at p
  exact p

theorem general (h : Bound z v) (hz : Zone z) (ha : a ≤ i) (hb : b ≤ i) (w : ℕ)
    (hv : 3 ≤ v.length) :
    flow z i a b (w::v) ≤ A z (v.length+1) ∧
    (flow z i a b (w::v)=A z (v.length+1) → w=(i-a)+(i-b)+2) := by
  by_cases p : w=0
  · subst w
    have f := zero_strict h hz ha hb hv
    exact ⟨f.le,fun e => (f.ne e).elim⟩
  by_cases q : w ≤ (i-a)+(i-b)+1
  · have f : flow z i a b (w::v) < A z (v.length+1) := by
      rw [thin z _ (by omega) q]
      linarith [half h hz ha hb (show 0 < w by omega) hv,half h hz hb ha (show 0 < w by omega) hv]
    exact ⟨f.le,fun e => (f.ne e).elim⟩
  obtain ⟨d,hd,s⟩ : ∃ d, 2 ≤ d ∧ w=(i-a)+(i-b)+d :=
    ⟨w-((i-a)+(i-b)),by omega,by omega⟩
  have f := h.wide hz ha hb hd s
  rw [← budget_two z (show 4≤v.length+1 by omega)]
  rcases eq_or_lt_of_le hd with e|e
  · subst d
    exact ⟨f,fun _ => s⟩
  have k := f.trans_lt (mul_lt_mul_of_pos_left (hz.strict (by omega) e) (pow_pos hz.pos 2))
  exact ⟨k.le,fun r => (k.ne r).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
