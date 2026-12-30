module
public import WordBases.FoldQuartetChoice
public import WordBases.FoldQuartetUniform

/-! Above four positive sites all supports are excluded throughout the band. In the smaller zone only three and four remain. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem triple_lower (hz : 0 < z) (hn : 3 ≤ n) : splitValue z n ≤ peak z n/z^2 := by
  obtain ⟨p,q,g,_⟩ := halves hn
  have e := (peak_spec hz n).2.1 _ ((challenger_length p q).trans g)
  rw [splitValue,le_div_iff₀' (pow_pos hz 2),← mul_assoc,← challenger_mass z p q]
  exact e

theorem quadratic (h : Band n z) (hn : 3 ≤ n) :
    term (scaled n z) 2 ≤ peak z n/z^2 := by
  have p : scaled n z/2 ≤ rate z (SparseEnds.lower n) :=
    half_bound h.pos (by linarith only [h.low]) hn
  have q := p.trans (rate_le h.pos (halves hn).2.2.2.1)
  have u := div_nonneg (scaled_nonneg (by omega : 1 ≤ n) z) (by norm_num : (0:ℝ) ≤ 2)
  rw [term,Nat.cast_ofNat,sq]
  exact (mul_le_mul p q u (u.trans p)).trans (triple_lower h.pos hn)

theorem quartic (h : Band n z) (hn : 3 ≤ n) :
    term (scaled n z) 4 + 9004*z < peak z n/z^2 := by
  have u := scaled_nonneg (by omega : 1 ≤ n) z
  rcases le_or_gt (scaled n z) 4 with p|p
  · have a := term_le u p 4
    have b : term 4 4=(1:ℝ) := by norm_num [term]
    linarith only [a,b,end_floor h.pos (by omega : 2 ≤ n),h.low,u]
  have g := pow_le_pow_left₀ u h.scaled_le 2
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) p.le 2
  have q := quadratic h hn
  norm_num only [term,Nat.cast_ofNat] at q ⊢
  linarith only [q,h.low,l,mul_le_mul_of_nonneg_right g (sq_nonneg (scaled n z))]

theorem four_bound (h : Band n z) (hn : 3 ≤ n) (g : ls.length=n)
    (p : mass z ls=peak z n) : occupied ls ≤ 4 := by
  by_contra! bad
  let r := occupied ls-1
  have b : 4 ≤ r := by unfold r;omega
  have t := uniform h g (show occupied ls=r+1 by unfold r;omega) (by omega)
  rw [p] at t
  have u := mul_pos (length_pos (by omega : 2 ≤ n)) (pow_pos h.pos 2)
  have f := remote (show 0 < scaled n z from u) h.scaled_le b
  rw [later _ (by omega : 2 ≤ r),later _ (by decide : 2 ≤ 4)] at f
  linarith only [t,f,quartic h hn]

theorem ranks (h : Zone n z) (g : ls.length=n) (p : mass z ls=peak z n) :
    occupied ls=3 ∨ occupied ls=4 := by
  have hn := h.len
  have d := four_bound h.band (by omega) g p
  by_contra! bad
  have a := (sparse h.pos (by omega : 2 ≤ n) g (by omega)).1
  rw [p,ends_mass z (by omega)] at a
  have t := (SparseEnds.beyond h.pos h.down (by omega : 3 ≤ n) (by
    change 11/2 ≤ scaled n z
    linarith only [h.left])).trans_le (triple_lower h.pos (by omega))
  exact ((lt_div_iff₀' (pow_pos h.pos 2)).mp t).not_ge a

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
