module
public import WordBases.FoldShiftedTheorem

/-! The homogeneous envelope includes the empty product. It is stable under multiplication by a new gap. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem roof_exists (hx : 0 ≤ x) :
    ∃ r : ℕ, ∀ k : ℕ, term x k ≤ term x r := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have f : 0 ∈ range (m+1) := mem_range.mpr (by omega)
  obtain ⟨r,_,best⟩ := exists_max_image _ (term x) ⟨0,f⟩
  refine ⟨r,fun k => ?_⟩
  by_cases e : k < m+1
  · exact best k (mem_range.mpr e)
  have a : x ≤ k := hm.le.trans (Nat.cast_le.mpr (by omega))
  exact (tail_le hx a).trans ((term_zero x).ge.trans (best 0 f))

def roof (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then term x (roof_exists hx).choose else 1

theorem roof_spec (hx : 0 ≤ x) :
    (∀ r : ℕ, term x r ≤ roof x) ∧ ∃ r : ℕ, roof x = term x r := by
  rw [roof,dite_eq_left hx]
  exact ⟨(roof_exists hx).choose_spec,_,rfl⟩

theorem roof_one (hx : 0 ≤ x) : 1 ≤ roof x :=
  (term_zero x).ge.trans ((roof_spec hx).1 0)

theorem roof_pos (hx : 0 ≤ x) : 0 < roof x :=
  zero_lt_one.trans_le (roof_one hx)

theorem roof_mono (hx : 0 ≤ x) (e : x ≤ y) : roof x ≤ roof y := by
  obtain ⟨r,h⟩ := (roof_spec hx).2
  exact h.le.trans ((term_le hx e r).trans ((roof_spec (hx.trans e)).1 r))

theorem roof_step (hx : 0 ≤ x) (hy : 0 ≤ y) : y * roof x ≤ roof (x+y) := by
  obtain ⟨r,h⟩ := (roof_spec hx).2
  rw [h]
  exact (product_step hx hy r).trans ((roof_spec (add_nonneg hx hy)).1 _)

theorem roof_le (hx : 0 ≤ x) : roof x ≤ envelope x := by
  obtain ⟨r,h⟩ := (roof_spec hx).2
  rw [h]
  have f := (envelope_spec hx).1 r
  by_cases e : r=1
  · subst r
    rw [first] at f
    rw [term_one]
    linarith only [f]
  simpa only [branch,ite_eq_right e] using f

theorem roof_slack (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*((x+1)*roof x)+roof (x+y) ≤ (x+y+1)*roof (x+y) := by
  linarith only [mul_le_mul_of_nonneg_left (roof_step hx hy) hx,
    mul_le_mul_of_nonneg_left (roof_mono hx (by linarith only [hy] : x ≤ x+y)) hy]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
