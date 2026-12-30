module
public import WordBases.FoldPeakBounds

/-! At most one strip can move while the other endpoint is ahead. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem Bound.ahead (h : Bound z v) (hz : Zone z) (w : ℕ) (hb : i < b) :
    flow z i a b (w::v) ≤ cap z (v.length+1) (max a b-i) ∧
    (a≠b → flow z i a b (w::v) ≤ z*cap z (v.length+1) (max a b-i)) := by
  have p := hz.pos
  rw [show max a b-i=max a b-(i+1)+1 by omega,cap_succ]
  by_cases e : w=0
  · rw [e,flow_zero]
    exact ⟨h.stay ..,h.extra (i+1) a b (by omega)⟩
  suffices k : flow z i a b (w::v) ≤ z*cap z v.length (max a b-(i+1)) from
    ⟨k.trans (mul_le_of_le_one_left (hz.nonneg ..) hz.upper),fun _ => k⟩
  rw [forced z _ _ _ hb]
  by_cases f : fits i a w
  · have ⟨u,r⟩ := f.resolve_left e
    rw [left_price z _ _ u r]
    exact mul_le_mul_of_nonneg_left ((h.stay ..).trans (hz.anti _ (by omega))) p.le
  rw [invalid z _ (fun g => f g.1)]
  exact mul_nonneg p.le (hz.nonneg ..)

theorem extend (hz : Zone z) (h : Bound z v) (f : Ready z (w::v)) :
    Bound z (w::v) := by
  apply f.bound hz
  intro i a b e
  rw [List.length_cons]
  by_cases g : i < b
  · exact h.ahead hz w g
  rw [flip z i b,max_comm a b]
  have q := h.ahead (i:=i) (a:=b) (b:=a) hz w (by omega)
  exact ⟨q.1,fun ne => q.2 ne.symm⟩

theorem empty (hz : Zone z) : Bound z [] := by
  have f : Ready z [] := by
    intro i a b _ _
    refine ⟨?_,fun _ _ e => by simp at e,fun _ _ _ => Or.inl rfl⟩
    simp [flow_nil,A]
    split <;> norm_num
  apply f.bound hz
  intro i a b e
  rw [flow_nil,ite_eq_right (by omega)]
  exact ⟨hz.nonneg ..,fun _ => mul_nonneg hz.pos.le (hz.nonneg ..)⟩

theorem single (hz : Zone z) (w : ℕ) : Bound z [w] := by
  apply extend hz (empty hz)
  intro i a b hab hb
  have p := pow_pos hz.pos 2
  refine ⟨?_,fun _ _ e => by simp at e,?_⟩
  · rw [last z w (hab.trans hb) hb]
    change _ ≤ z^2
    split <;> linarith
  rintro rfl e
  subst b
  rw [last z w le_rfl le_rfl]
  change _ = z^2 → _
  split
  · next g => exact fun _ => Or.inl (by rw [show w=2 by omega];rfl)
  exact fun g => (p.ne g).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
