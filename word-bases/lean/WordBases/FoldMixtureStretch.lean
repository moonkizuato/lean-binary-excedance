module
public import WordBases.FoldMixtureMirror
public import WordBases.FoldMixtureUniform

/-! A long part of residue seventeen contributes nothing below the threshold eighteen. This gives a lower bound for the count error at one of its two ends. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem empty_tail (h : 67500 ≤ m) (t : m%27=17) :
    tally (endBlock m) (beginCell (m+1)) 18 = 0 := by
  have g : below (endBlock m) (beginCell (m+1)) 18 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro n e
    obtain ⟨⟨l,r⟩,b⟩ := mem_below.mp e
    have a := begin_bound h
    have v := lengths_23 m
    unfold runLength at v
    have hn : 2 ≤ n := by omega
    have q := le_of_not_gt (mt ((begin_lt (m:=m+1) hn).mpr) (not_lt.mpr r))
    rw [Nat.cast_add,Nat.cast_one] at q
    rw [flat_value h l.le r,upper_residue h t] at b
    linarith only [q,b]
  rw [tally,g,card_empty,Nat.cast_zero]

theorem wide_tail (j : ℕ) :
    endBlock (27*j+17)+8*j+3=beginCell (27*j+17+1) := by
  unfold beginCell endBlock
  have a : 4*(27*j+17+1)^2=27*(108*j^2+144*j+48) := by ring
  have b : 4*(27*j+17)^2+65=27*(108*j^2+136*j+45)+6 := by ring
  rw [a,b]
  omega

theorem stretch (h : 2500 ≤ j) :
    err 675000000 (beginCell (27*j+17+1)) 18 + 8/3*(j:ℝ) <
      err 675000000 (endBlock (27*j+17)) 18 := by
  have hm : 67500 ≤ 27*j+17 := by omega
  have a := begin_bound hm
  have b := lengths_23 (27*j+17)
  unfold runLength at b
  have g : (endBlock (27*j+17):ℝ)+8*(j:ℝ)+3=beginCell (27*j+17+1) := by
    exact_mod_cast wide_tail j
  rw [err_add (show 675000000 ≤ endBlock (27*j+17) by omega) (block_end hm).le]
  have e : err (endBlock (27*j+17)) (beginCell (27*j+17+1)) 18 =
      -((beginCell (27*j+17+1):ℝ)-endBlock (27*j+17))*(22/62) := by
    rw [err,empty_tail hm (by omega),centre le_rfl (by norm_num)]
    ring
  linarith only [e,g,Nat.cast_nonneg (α:=ℝ) j]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
