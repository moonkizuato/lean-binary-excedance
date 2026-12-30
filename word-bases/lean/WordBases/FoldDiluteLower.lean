module
public import WordBases.FoldDiluteRounding

/-! At each relevant support size, an explicit list gives a positive linear correction uniformly in the length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds Moment

theorem pattern_credit (h : Regime B n z) (e : (r:ℝ) ≤ scaled n z)
    (hr : 2 ≤ r) (u : n-1 ≤ k*r) (p : k ≤ d+r) :
    term (scaled n z) r+z ≤ rate z d*((k:ℝ)*z^2)^(r-1) := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn : 1 ≤ n := by have := room_for_gaps h e;omega
  have hz := h.pos
  have a : 1 ≤ scaled n z / r := (one_le_div hp).mpr e
  have b : scaled n z / r ≤ (k:ℝ)*z^2 := by
    have q := Nat.cast_le (α:=ℝ) |>.mpr u
    rw [Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul] at q
    rw [div_le_iff₀ hp,scaled]
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg z)]
  have l : ((k:ℝ)*z^2)^r = (k:ℝ)*z^2*((k:ℝ)*z^2)^(r-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have q := one_le_pow₀ (n:=r-1) (a.trans b)
  calc
    _ ≤ ((k:ℝ)*z^2)^r + z*((k:ℝ)*z^2)^(r-1) :=
      add_le_add (pow_le_pow_left₀ (zero_le_one.trans a) b r)
        (le_mul_of_one_le_right hz.le q)
    _ ≤ _ := by
      rw [l,← add_mul]
      exact mul_le_mul_of_nonneg_right (gap_credit h e p) (zero_le_one.trans q)

theorem support_lower (h : Regime B n z) (e : (r:ℝ) ≤ scaled n z) (hr : 2 ≤ r) :
    ∃ ls : List ℕ, ls.length=n ∧ occupied ls=r+1 ∧
      z^2*(term (scaled n z) r+z) ≤ mass z ls := by
  obtain ⟨d,k,hd,hk,len,u,p⟩ := integer_gaps (by omega : 0 < r) (room_for_gaps h e)
  have b := pattern_credit h e hr u p
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show m+2-1=m+1 by omega] at len b
  exact ⟨pattern d k m,(pattern_length hd hk m).trans len.symm,pattern_count hd hk m,
    (mul_le_mul_of_nonneg_left b (sq_nonneg z)).trans (pattern_lower h.pos hd hk m)⟩

theorem peak_above (h : Regime B n z) (e : (r:ℝ) ≤ scaled n z) (hr : 2 ≤ r) :
    term (scaled n z) r+z ≤ peak z n/z^2 := by
  obtain ⟨ls,g,_,b⟩ := support_lower h e hr
  rw [le_div_iff₀ (pow_pos h.pos _),mul_comm]
  exact b.trans ((peak_spec h.pos n).2.1 _ g)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
