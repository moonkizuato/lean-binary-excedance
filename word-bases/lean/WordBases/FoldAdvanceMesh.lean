module
public import WordBases.FoldAdvanceOpen

/-! Exactly two mesh points lie in the open interval of disagreement when the nominal square is separated. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def mesh (n j : ℕ) := (j:ℝ)/((n:ℝ)-1)

theorem mesh_spec (hn : 2 ≤ n) (j : ℕ) : ((n:ℝ)-1)*mesh n j=j :=
  mul_div_cancel₀ _ (length_pos hn).ne'

theorem mesh_probe (hn : 2 ≤ n) (r j : ℕ) :
    mesh n j=probe n r (forecast n r-j) := by
  apply mul_left_cancel₀ (length_pos hn).ne'
  rw [mesh_spec hn]
  have h := probe_eq hn r (forecast n r-j)
  unfold forecast at *
  linarith only [h]

theorem mesh_switch (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    mesh n (tick n r-2) < threshold n r ∧ threshold n r < mesh n (tick n r-1) ∧
      mesh n (tick n r) < sample (junction r) n ∧
      sample (junction r) n < mesh n (tick n r+1) := by
  have l := tick_large hr e
  have d := size_two e
  obtain ⟨⟨a,b⟩,c,h⟩ := open_cells hr e f
  unfold forecast at a b
  unfold actual at c h
  unfold mesh
  rw [div_lt_iff₀' (length_pos d),lt_div_iff₀' (length_pos d),div_lt_iff₀' (length_pos d),
    lt_div_iff₀' (length_pos d),Nat.cast_sub (by omega : 2 ≤ tick n r),
    Nat.cast_sub (by omega : 1 ≤ tick n r),Nat.cast_succ]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,h]

theorem mesh_mono (hn : 2 ≤ n) (a : i ≤ j) : mesh n i ≤ mesh n j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (length_pos hn).le

theorem two_points (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) (j : ℕ) :
    (threshold n r < mesh n j ∧ mesh n j < sample (junction r) n) ↔
      j=tick n r-1 ∨ j=tick n r := by
  have l := tick_large hr e
  have d := size_two e
  obtain ⟨a,b,c,h⟩ := mesh_switch hr e f
  constructor
  · rintro ⟨x,y⟩
    have u : tick n r-2 < j := lt_of_not_ge (fun g => (a.trans x).not_ge (mesh_mono d g))
    have v : j < tick n r+1 := lt_of_not_ge (fun g => (y.trans h).not_ge (mesh_mono d g))
    omega
  rintro (rfl|rfl)
  · exact ⟨b,(mesh_mono d (by omega : tick n r-1 ≤ tick n r)).trans_lt c⟩
  exact ⟨b.trans_le (mesh_mono d (by omega)),c⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
