module
public import WordBases.FoldQuartetMaximum

/-! A half-weight comparison at a winning four-site vector precludes every later return to smaller supports. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem four_half (h : Band n z) (hn : 3 ≤ n) (g : ls.length=n)
    (w : mass z ls=peak z n) (e : occupied ls=4) :
    2^(2*occupied ls)*mass (z/2) ls < 2*mass z ls := by
  have a := support_bound h.half g (show occupied ls=3+1 from e) (by decide)
  rw [half_scaled] at a
  have b := quadratic h hn
  have c := end_floor h.pos (by omega : 2 ≤ n)
  have d := mul_le_mul_of_nonneg_right h.scaled_le (sq_nonneg (scaled n z))
  have t : term (scaled n z) 3 ≤ 28/27*(peak z n/z^2) := by
    norm_num only [term,Nat.cast_ofNat] at b ⊢
    linarith only [b,d]
  have u : term (scaled n z) 3+17792*z < 2*(peak z n/z^2) := by
    linarith only [t,c,h.low,scaled_nonneg (by omega : 1 ≤ n) z]
  have v := mul_lt_mul_of_pos_right u (pow_pos h.pos 2)
  rw [mul_assoc,div_mul_cancel₀ _ (pow_pos h.pos 2).ne'] at v
  rw [e,w]
  norm_num [cost,ceiling,term] at a v ⊢
  linarith only [a,v]

theorem persist (h : Band n z) (hn : 3 ≤ n) (p : z < y) (v : Wins n z 3)
    (g : ls.length=n) (w : mass y ls=peak y n) : 4 ≤ occupied ls := by
  obtain ⟨vs,e,f,k⟩ := v
  by_contra! bad
  have r := less_at_larger h.pos p (by omega : occupied ls < occupied vs)
    (((peak_spec h.pos n).2.1 ls g).trans_eq f.symm) (four_half h hn e f k)
  exact r.not_ge (((peak_spec (h.pos.trans p) n).2.1 vs e).trans_eq w.symm)

theorem switch_of_tie (h : Zone n z) (p : Wins n z 2) (q : Wins n z 3) :
    Switch n 2 z := by
  have hn : 3 ≤ n := by have := h.len;omega
  refine ⟨h.pos,p,q,fun _ g f => ranks h g f,?_,?_⟩
  · intro x hx e ls g f
    have b := h.band.down hx e.le
    have d := four_bound b hn g f
    by_contra! bad
    obtain ⟨ys,l,u,w⟩ := p
    have t := persist b hn e ⟨ls,g,f,by omega⟩ l u
    omega
  intro y e ls g f
  exact persist h.band hn e q g f

theorem tie (h : Zone n z) :
    Switch n 2 z ↔ splitValue z n=four n z :=
  ⟨fun s => le_antisymm ((four_iff h).mp s.right) ((three_iff h).mp s.left),
    fun e => switch_of_tie h ((three_iff h).mpr e.ge) ((four_iff h).mpr e.le)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
