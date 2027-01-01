module
public import WordBases.FoldGrowingMass

/-! The rounded test word still beats the limiting power whenever the rank fits inside the scaled length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Light.index (h : Light n z) (e : (r:ℝ) ≤ scaled n z) :
    ((r:ℝ)+1)*z ≤ 1 := by
  have t := mul_le_mul_of_nonneg_right e h.pos.le
  have d := Nat.cast_nonneg (α:=ℝ) r
  linarith only [h.small,t,h.pos,mul_nonneg d h.pos.le]

theorem Light.room_for_gaps (h : Light n z) (e : (r:ℝ) ≤ scaled n z) :
    r*r+1 ≤ n := by
  have a : (r:ℝ)*z^2 ≤ 1 := by
    linarith only [h.low,h.pos,sq_nonneg z,mul_le_mul_of_nonneg_right (Light.index h e) h.pos.le]
  have b : (r:ℝ)*r ≤ (n:ℝ)-1 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.pos 2)
    rw [scaled] at e
    linarith only [e,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) r)]
  have c : (r:ℝ)*r+1 ≤ n := by linarith only [b]
  exact_mod_cast c

theorem Light.gap_credit (h : Light n z) (e : (r:ℝ) ≤ scaled n z)
    (p : k ≤ d+r) : (k:ℝ)*z^2+z ≤ rate z d := by
  have c : (k:ℝ) ≤ d+(r:ℝ) := by exact_mod_cast p
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right (Light.index h e) h.pos.le,
    mul_le_mul_of_nonneg_right c (sq_nonneg z)]

theorem Light.pattern_credit (h : Light n z) (e : (r:ℝ) ≤ scaled n z)
    (hr : 2 ≤ r) (u : n-1 ≤ k*r) (p : k ≤ d+r) :
    term (scaled n z) r+z ≤ rate z d*((k:ℝ)*z^2)^(r-1) := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn : 1 ≤ n := by have := Light.room_for_gaps h e;omega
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
      exact mul_le_mul_of_nonneg_right (Light.gap_credit h e p) (zero_le_one.trans q)

theorem Light.support_lower (h : Light n z) (e : (r:ℝ) ≤ scaled n z) (hr : 2 ≤ r) :
    ∃ ls : List ℕ, ls.length=n ∧ occupied ls=r+1 ∧
      z^2*(term (scaled n z) r+z) ≤ mass z ls := by
  obtain ⟨d,k,hd,hk,len,u,p⟩ := integer_gaps (by omega : 0 < r) (Light.room_for_gaps h e)
  have b := Light.pattern_credit h e hr u p
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show m+2-1=m+1 by omega] at len b
  exact ⟨pattern d k m,(pattern_length hd hk m).trans len.symm,pattern_count hd hk m,
    (mul_le_mul_of_nonneg_left b (sq_nonneg z)).trans (pattern_lower h.pos hd hk m)⟩

theorem Light.peak_above (h : Light n z) (e : (r:ℝ) ≤ scaled n z) (hr : 2 ≤ r) :
    term (scaled n z) r+z ≤ peak z n/z^2 := by
  obtain ⟨ls,g,_,b⟩ := Light.support_lower h e hr
  rw [le_div_iff₀ (pow_pos h.pos _),mul_comm]
  exact b.trans ((peak_spec h.pos n).2.1 _ g)

theorem Light.envelope_lower (h : Light n z) (hn : 2 ≤ n) :
    envelope (scaled n z) ≤ peak z n/z^2 := by
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  rcases (envelope_formula hx).2.2 with e|⟨r,hr,p,e⟩
  · exact e.le.trans (end_floor h.pos hn)
  rw [e]
  exact (le_add_of_nonneg_right h.pos.le).trans (Light.peak_above h p.le hr)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
