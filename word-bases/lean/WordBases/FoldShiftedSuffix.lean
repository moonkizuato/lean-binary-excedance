module
public import WordBases.FoldShiftedLocal

/-! A single endpoint shift with a quadratic remainder, uniform in the digit values of the suffix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem propagate (p : Fine B n z) (a : j < i) (hi : i < n)
    (hc : 0 ≤ C) (u : C ≤ 2*z)
    (q : x ≤ term (SparseEnds.distance z n i+2*z) r + fee B r*z^2) :
    (((i-j:ℕ):ℝ)*z^2+C)*x+4*z^2*ceiling B ≤
      term (SparseEnds.distance z n j+C+2*z) (r+1)+fee B (r+1)*z^2 := by
  have hz := p.pos
  have w : 0 ≤ ((i-j:ℕ):ℝ)*z^2+C := by positivity
  have d := distance_nonneg z hi
  have l := add_le_add (width_bound p.toRegime hi j) (show C ≤ 1 by linarith [p.low])
  have t := charge (z:=z) (show 0 ≤ SparseEnds.distance z n i+2*z by positivity) w l r
  have e : SparseEnds.distance z n j+C+2*z =
      SparseEnds.distance z n i+2*z+(((i-j:ℕ):ℝ)*z^2+C) := by
    rw [shift_distance z n a]
    ring
  rw [e]
  exact (add_le_add (mul_le_mul_of_nonneg_left q w) le_rfl).trans t

theorem suffix (p : Fine B n z) (hw : 0 < w) (g : j < i) (e : i+1+ls.length=n)
    (d : occupied ls=r) (t : budget B (r+1) ≤ band z i j s (w::ls)) :
    TailEstimate B n z i j s w ls r := by
  induction r generalizing i j s w ls with
  | zero => exact last p hw g e d s
  | succ r ih =>
    obtain ⟨l,b,ys,hb,dy,rfl⟩ := extract d
    have hi : i < n := by omega
    let k := i+1+l
    have f : k+1+ys.length=n := by
      simp only [List.length_append,List.length_replicate,List.length_cons] at e
      unfold k
      omega
    obtain ⟨a,u,v⟩ := through_link p hw e t
    rw [band_skip] at v
    have h : i < k := by unfold k; omega
    have c := (through_link p hb f v).1
    have zt := without_credit (ih hb h f dy v) p.pos
    intro C hc o
    rw [band_skip]
    have bnd := transfer p hw hb (by rfl : i+1+l=k) f a c u
      ((reserve_bound B (r+1)).trans v) hc
    exact bnd.trans (propagate p g hi hc o zt)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
