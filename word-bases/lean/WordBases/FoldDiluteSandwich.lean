module
public import WordBases.FoldDiluteEnvelope

/-! A quantitative finite comparison valid throughout the bounded joint scaling region. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds Moment

theorem end_floor (hz : 0 < z) (hn : 2 ≤ n) :
    2+scaled n z ≤ peak z n/z^2 := by
  rw [le_div_iff₀ (pow_pos hz _),mul_comm]
  have g := (peak_spec hz n).2.1 _ (SparseEnds.ends_length hn)
  rw [ends_mass z hn] at g
  exact g

theorem envelope_lower (h : Regime B n z) (hn : 2 ≤ n) :
    envelope (scaled n z) ≤ peak z n/z^2 := by
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  rcases (envelope_formula hx).2.2 with e|⟨r,hr,p,e⟩
  · exact e.le.trans (end_floor h.pos hn)
  rw [e]
  exact (le_add_of_nonneg_right h.pos.le).trans (peak_above h p.le hr)

theorem gain (h : Regime B n z) (hr : 2 ≤ r)
    (e : branch (scaled n z) r=envelope (scaled n z)) (hn : 2 ≤ n) :
    envelope (scaled n z)+z ≤ peak z n/z^2 := by
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have a := relevant hx (((envelope_spec hx).1 1).trans e.ge)
  have p := (a.resolve_left (by omega)).2
  rw [← e,later _ hr]
  exact peak_above h p.le hr

theorem fiber_upper (h : Regime B n z) (hn : 2 ≤ n) (g : ls.length=n) :
    mass z ls/z^2 ≤ envelope (scaled n z)+cost B*z := by
  rw [div_le_iff₀ (pow_pos h.pos _),mul_comm _ (z^2)]
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  obtain ⟨a,b,_⟩ := envelope_formula hx
  rcases le_or_gt (occupied ls) 2 with p|p
  · exact (two_site_bound h hn g p).trans (mul_le_mul_of_nonneg_left
      (a.trans (le_add_of_nonneg_right (mul_nonneg (cost_pos B).le h.pos.le))) (sq_nonneg z))
  have hr : 2 ≤ occupied ls-1 := by omega
  exact (support_bound h g (by omega) hr).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (b _ hr) _) (sq_nonneg z))

theorem sandwich (h : Regime B n z) (hn : 2 ≤ n) :
    0 ≤ peak z n/z^2-envelope (scaled n z) ∧
    peak z n/z^2-envelope (scaled n z) ≤ cost B*z := by
  refine ⟨sub_nonneg.mpr (envelope_lower h hn), ?_⟩
  obtain ⟨ls,g,e⟩ := (peak_spec h.pos n).2.2
  rw [← e]
  linarith only [fiber_upper h hn g]

theorem active (h : Regime B n z) (hn : 2 ≤ n) (g : ls.length=n)
    (p : mass z ls=peak z n) :
    ∃ r : ℕ, 0 < r ∧ occupied ls=r+1 ∧
      envelope (scaled n z) ≤ branch (scaled n z) r+cost B*z := by
  have hz := h.pos
  have o := (peak_spec hz n).2.1 _ (SparseEnds.ends_length hn)
  rcases le_or_gt (occupied ls) 2 with a|a
  · have b := sparse hz hn g a
    have e := b.2.mp (le_antisymm b.1 (o.trans p.ge))
    subst ls
    refine ⟨1,by decide,ends_count hn,?_⟩
    rw [first]
    have u := envelope_lower h hn
    rw [← p,ends_mass z hn,mul_div_cancel_left₀ _ (pow_pos hz 2).ne'] at u
    exact u.trans (le_add_of_nonneg_right (mul_nonneg (cost_pos B).le hz.le))
  let k := occupied ls-1
  have hk : 2 ≤ k := by unfold k;omega
  refine ⟨k,by omega,by unfold k;omega,?_⟩
  rw [later _ hk]
  refine (envelope_lower h hn).trans ?_
  rw [← p,div_le_iff₀ (pow_pos h.pos _),mul_comm _ (z^2)]
  exact support_bound h g (by unfold k;omega) hk

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
