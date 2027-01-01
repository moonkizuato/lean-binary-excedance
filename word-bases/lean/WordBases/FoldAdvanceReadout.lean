module
public import WordBases.FoldAdvanceMesh

/-! Four consecutive queries separate the true and predicted changes, even for the last guaranteed rank. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem four_local (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r)
    (l : tick n r-2 ≤ j) (u : j ≤ tick n r+1) :
    LocalPair n r (mesh n j) ∧ |scaled n (mesh n j)-junction r| < 1/2 := by
  have v : 0 < r := by omega
  have mu := tick_large hr e
  have hn := size_two e
  have a : (tick n r:ℝ) ≤ j+2 := by exact_mod_cast (show tick n r ≤ j+2 by omega)
  have b : (j:ℝ) ≤ tick n r+1 := by exact_mod_cast u
  obtain ⟨d,g⟩ := (open_cells hr e f).1
  have x : |forecast n r-j| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [d,g,a,b]
  rw [mesh_probe hn]
  obtain ⟨c,w⟩ := sample_spec (junction_pos v) hn
  have t := (small_weight (span_large v) (length_span e) c
    (by rw [w];linarith only [(span_bound v le_rfl).1])).1.low
  have p : 3*sample (junction r) n < junction r := by
    linarith only [t,junction_min v]
  exact ⟨probe_choice v e (x.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) r])),
    (probe_scaled hn v x p).trans_lt (by linarith only [t])⟩

theorem readout (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    Only n (mesh n (tick n r-2)) r ∧ Only n (mesh n (tick n r-1)) (r+1) ∧
      Only n (mesh n (tick n r)) (r+1) ∧ Only n (mesh n (tick n r+1)) (r+1) := by
  have h : 0 < r := by omega
  have s₀ := (cubic_switch h e).1
  have l := tick_large hr e
  obtain ⟨a,b,_,_⟩ := mesh_switch hr e f
  have right_side {j : ℕ} (q : tick n r-1 ≤ j) (g : j ≤ tick n r+1) :
      Only n (mesh n j) (r+1) := by
    intro ls h₀ u
    have t := s₀.after _ (b.trans_le (mesh_mono (size_two e) q)) ls h₀ u
    have c := (four_local hr e f (by omega) g).1.2 ls h₀ u
    omega
  refine ⟨?_,right_side le_rfl (by omega),right_side (by omega) (by omega),
    right_side (by omega) le_rfl⟩
  intro ls h₀ u
  have p := (four_local hr e f (le_refl _) (by omega)).1
  have t := s₀.before _ p.1 a ls h₀ u
  have := p.2 ls h₀ u
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
