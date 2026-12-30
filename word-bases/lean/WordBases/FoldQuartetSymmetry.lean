module
public import WordBases.FoldQuartetShape

/-! At unequal outer gaps the overlap loses a full mesh unit. A mesh-square error is all a winner can afford. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem off_axis (h : Zone n z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : n=a+b+c+1) (v : a ≠ c) :
    score z a b c < target n z-11*z^4 := by
  have g : Layout n a (a+b) c a c := ⟨ha,by omega,hc,ha,hc,by omega,by omega⟩
  have t := roof_bound h g
  have u : 2*bonus z a c+1 ≤ SparseEnds.side z a+SparseEnds.side z c := by
    rw [bonus,ite_eq_right v,SparseEnds.side,SparseEnds.side]
    have l : ((min a c:ℕ):ℝ) ≤ a := by exact_mod_cast min_le_left a c
    have r : ((min a c:ℕ):ℝ) ≤ c := by exact_mod_cast min_le_right a c
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg z),
      mul_le_mul_of_nonneg_right r (sq_nonneg z),h.low]
  rw [roof,base,span,Nat.add_sub_cancel_left] at t
  rw [score]
  linarith only [t,mul_le_mul_of_nonneg_left u (sq_nonneg z),pow_pos h.pos 2,
    mul_le_mul_of_nonneg_right h.square (sq_nonneg z)]

theorem symmetric (h : Zone n z) (len : ls.length=n) (o : occupied ls=4)
    (win : mass z ls=peak z n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=a+b+a+1 ∧
      ls=word a b a ∧ peak z n/z^2=score z a b a := by
  obtain ⟨a,b,c,ha,hb,hc,e,u,v⟩ := forced_word h len o win
  have r : a=c := by
    by_contra bad
    exact (off_axis h ha hb hc e bad).not_ge ((target_lower h).trans_eq v)
  subst c
  exact ⟨a,b,ha,hb,e,u,v⟩

theorem sharp_peak (h : Zone n z) (v : Wins n z 3) :
    target n z-11*z^4 ≤ peak z n/z^2 ∧ peak z n/z^2 ≤ target n z+z^4/2 := by
  obtain ⟨ls,len,win,o⟩ := v
  obtain ⟨a,b,ha,hb,e,_,q⟩ := symmetric h len o win
  have g : Layout n a (a+b) a a a := ⟨ha,by omega,ha,ha,ha,by omega,by omega⟩
  refine ⟨target_lower h,?_⟩
  rw [q,balanced_score]
  have t := roof_bound h g
  rw [roof,base,span,Nat.add_sub_cancel_left,SparseEnds.side] at t
  linarith only [t]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
