module
public import WordBases.FoldDiluteHalf

/-! Once a sufficiently light optimizer has k positive digits, no optimizer at any higher weight can have fewer. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

theorem less_at_larger {vs : List ℕ} (hz : 0 < z) (p : z < y)
    (e : occupied vs < occupied ls) (h : mass z vs ≤ mass z ls)
    (d : 2^(2*occupied ls)*mass (z/2) ls < 2*mass z ls) :
    mass y vs < mass y ls := by
  have hy := hz.trans p
  let t := z/y
  have hp : 0 < t := div_pos hz hy
  have lt : t < 1 := (div_lt_one hy).mpr p
  have a : t*y=z := div_mul_cancel₀ _ hy.ne'
  have f := half_comparison hp lt.le hy ls
  rw [a] at f
  have u := degree_upper hp lt.le hy (show 2*occupied vs ≤ 2*occupied ls-1 by omega)
  rw [a] at u
  have b := mul_lt_mul_of_pos_left d (sub_pos.mpr lt)
  have g : t * mass z ls < t^(2*occupied ls)*mass y ls := by
    linarith only [b,f]
  have y' := mul_le_mul_of_nonneg_left (u.trans h) hp.le
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*occupied ls)] at y'
  exact lt_of_mul_lt_mul_left (y'.trans_lt g) (pow_nonneg hp.le _)

theorem winner_min (hz : 0 < z) (hn : 2 ≤ n) (g : ls.length=n)
    (p : mass z ls = peak z n) : 2 ≤ occupied ls := by
  by_contra! bad
  have u := (SparseEnds.sparse hz hn g bad.le).2.mp
    (le_antisymm (SparseEnds.sparse hz hn g bad.le).1
      (((peak_spec hz n).2.1 _ (SparseEnds.ends_length hn)).trans p.ge))
  rw [u,SparseEnds.ends_count hn] at bad
  omega

theorem monotone_support {vs : List ℕ} (h : Small B n z) (hn : 2 ≤ n)
    (p : z < y) (l : ls.length=n) (v : vs.length=n)
    (e : mass z ls = peak z n) (f : mass y vs = peak y n) :
    occupied ls ≤ occupied vs := by
  have hz := h.pos
  have hy := hz.trans p
  have a := winner_min hy hn v f
  by_contra! bad
  have b := half_defect h hn l e (by omega)
  have u := less_at_larger hz p bad (((peak_spec hz n).2.1 vs v).trans e.ge) b
  exact u.not_ge (((peak_spec hy n).2.1 ls l).trans f.ge)

theorem Small.down (h : Small B n z) (hy : 0 < y) (g : y ≤ z) : Small B n y := by
  have a := ceiling_pos B
  have b := cost_pos B
  refine ⟨⟨hy,h.bound,?_,?_⟩,lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (by positivity)) h.tiny⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le g 2) (Nat.cast_nonneg n)).trans h.size
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 4)) a.le).trans
    h.small

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
