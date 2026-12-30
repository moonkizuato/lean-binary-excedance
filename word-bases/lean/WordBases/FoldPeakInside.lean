module
public import WordBases.FoldPeakPairs

/-! A cell ending one site before the boundary still leaves both strips a cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem before_last (h : Zone z) (x y : ℕ) (hb : b ≤ i+1) :
    flow z (i+1) (i+2) b [x,y] ≤ z^2 := by
  by_cases p : x=0
  · rw [p,flow_zero]
    exact (single h y).ready.le le_rfl (by omega)
  rw [flip z (i+1) b,forced z _ _ _ (by omega)]
  by_cases q : i+1 < b+x
  · rw [left_price z _ _ hb q,sq]
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    rcases eq_or_lt_of_le (show i+2 ≤ b+x by omega) with g|g
    · rw [← g]
      have f := (single h y).ready.le (le_refl (i+2)) (le_refl _)
      change _ ≤ z^2 at f
      nlinarith [h.pos,h.upper]
    have f := (single h y).less (i:=i+1) (a:=b+x) (b:=i+2) (q:=1)
      h (by omega) (by omega) (by omega)
    simpa [cap,D] using f
  rw [invalid z _ (by unfold fits;omega)]
  exact sq_nonneg _

theorem far_tail (h : Zone z) (x y : ℕ) (ha : i+3 ≤ a) (hb : b ≤ i+1) :
    z*flow z (i+1) a b [x,y] ≤ z^2 := by
  have q := (pair h x y).less (q:=3) (i:=i) (a:=a) (b:=b) h
    (by omega) (by omega) (by omega)
  simp [cap,D,A] at q
  rw [sq]
  exact mul_le_mul_of_nonneg_left q h.pos.le

theorem Zone.zsq (h : Zone z) : z^2 ≤ z := by nlinarith [h.pos,h.upper]

theorem Zone.simple (h : Zone z) : 1 ≤ z*(1+z) := by nlinarith [h.base]

theorem small_single (h : Zone z) (x y : ℕ) (ha : a ≤ i) (hb : b ≤ i) (hw : 0 < w) :
    piece z i a b [x,y] w 0 ≤ z^2*(z*(1+z)) ∧
    (a+w≠i+1 → piece z i a b [x,y] w 0 ≤ z^2) := by
  by_cases f : i < a+w
  · rw [left_price z _ _ ha f]
    by_cases g : a+w=i+1
    · rw [g,flip z (i+1) b]
      have t : b < i+1 := by omega
      have r := (two_sites h x y t.le le_rfl).lag t rfl
      exact ⟨by linarith [mul_le_mul_of_nonneg_left r h.pos.le],fun v => (v rfl).elim⟩
    have p : z*flow z (i+1) (a+w) b [x,y] ≤ z^2 := by
      by_cases t : a+w=i+2
      · rw [t]
        exact (mul_le_mul_of_nonneg_left (before_last h x y (by omega)) h.pos.le).trans
          (mul_le_of_le_one_left (sq_nonneg _) h.upper)
      exact far_tail h x y (by omega) (by omega)
    exact ⟨p.trans (le_mul_of_one_le_right (sq_nonneg z) h.simple),fun _ => p⟩
  rw [invalid z _ (by unfold fits;omega)]
  exact ⟨(sq_nonneg _).trans (le_mul_of_one_le_right (sq_nonneg z) h.simple),fun _ => sq_nonneg _⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
