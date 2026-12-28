module
public import WordBases.ThinLight

/-! One-bit descent using only length limits on the rows of
maximum weight. The lighter row acquires the same bound. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Thin

theorem drop_one {x y z h : ℕ} (wx : wt x=h ∨ wt x+1=h)
    (wy : wt y=h) (wz : wt z=h)
    (cx : wt x=h → x<2^(h+1)) (cy : y<2^(h+1)) (cz : z<2^(h+1))
    (d : minor h x y z ^2=1) :
    x<2^(h+1) ∧ (3≤h → x%2=1 ∧ y%2=1 ∧ z%2=1) := by
  have sy : Shape (lead h y) := by rw [← wy]; exact shapes y (by rw [wy]; exact cy)
  have sz : Shape (lead h z) := by rw [← wz]; exact shapes z (by rw [wz]; exact cz)
  have e : det (lead h x) (lead h y) (lead h z)=1 ∨
      det (lead h x) (lead h y) (lead h z)= -1 := by
    rw [lead_det]
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
    omega
  obtain ⟨a,b⟩ := reduce_pair sy sz e
  suffices g : x<2^(h+1) ∧ (3≤h → x%2=1) from
    ⟨g.1,fun hi => ⟨g.2 hi,single_odd wy hi cy a,single_odd wz hi cz b⟩⟩
  rcases wx with full|lo
  · have sx : Shape (lead h x) := by rw [← full]; exact shapes x (by rw [full]; exact cx full)
    have r : det (lead h z) (lead h x) (lead h y)=1 ∨
        det (lead h z) (lead h x) (lead h y)= -1 := by
      unfold det at e ⊢
      rcases e with left|right
      · left; linarith only [left]
      right; linarith only [right]
    exact ⟨cx full,fun hi => single_odd full hi (cx full) (reduce_pair sx sy r).1⟩
  have r : det (light x) (lead h y) (lead h z)=1 ∨
      det (light x) (lead h y) (lead h z)= -1 := by
    rw [light,lo]
    simp only [opposite,det] at e ⊢
    rcases e with left|right
    · right; linarith only [left]
    left; linarith only [right]
  have z := lighter a b r
  exact ⟨by rw [← lo]; exact z.1,fun hi => z.2 (by omega)⟩

end Thin

end WordBases.Window.Head
