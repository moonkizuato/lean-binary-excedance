module
public import WordBases.FoldSpaceLocation
public import WordBases.FoldSpaceScaling

/-! Four integer comparisons enclose the exact real limit and identify its unique maximizing spacing. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {a b k l u q : ℕ}

def passes (a b k l u q : ℕ) : Bool := decide (
  0<a ∧ 0<b ∧ 0<k ∧ 0<q ∧ q<l ∧ l<u ∧
  massLeft b k l ≤ massRight a k l q ∧ massRight a k u q < massLeft b k u ∧
  (k=1 ∨ crossLeft (k-1) u q < crossRight (k-1) u q) ∧
  crossRight k l q < crossLeft k l q)

def Bracket (a b k l u q : ℕ) : Prop :=
  let z := (a:ℝ)/b
  (l:ℝ)/q ≤ rho z ∧ rho z < (u:ℝ)/q ∧ base z k=rho z ∧
    ∀ j : ℕ, 0<j → base z j=rho z → j=k

theorem sign_lo (hb : 0<b) (hq : 0<q)
    (c : massLeft b k l ≤ massRight a k l q) :
    residue ((a:ℝ)/b) ((l:ℝ)/q) k ≤ 0 := by
  apply nonpos_of_mul_nonpos_left _ (by positivity : 0<((b:ℝ)*(q:ℝ)^k)^2)
  rw [scale_rate _ _ _ hb hq]
  exact sub_nonpos.mpr (Nat.cast_le.mpr c)

theorem sign_hi (hb : 0<b) (hq : 0<q)
    (c : massRight a k u q < massLeft b k u) :
    0 < residue ((a:ℝ)/b) ((u:ℝ)/q) k := by
  apply pos_of_mul_pos_left _ (by positivity : 0≤((b:ℝ)*(q:ℝ)^k)^2)
  rw [scale_rate _ _ _ hb hq]
  exact sub_pos.mpr (Nat.cast_lt.mpr c)

theorem sign_cross_lo (hq : 0<q) (c : crossLeft k u q < crossRight k u q) :
    cross ((u:ℝ)/q) k < 0 := by
  apply neg_of_mul_neg_left _ (by positivity : 0≤(q:ℝ)^(k+2))
  rw [scale_cross _ _ hq]
  exact sub_neg.mpr (Nat.cast_lt.mpr c)

theorem sign_cross_hi (hq : 0<q) (c : crossRight k l q < crossLeft k l q) :
    0 < cross ((l:ℝ)/q) k := by
  apply pos_of_mul_pos_left _ (by positivity : 0≤(q:ℝ)^(k+2))
  rw [scale_cross _ _ hq]
  exact sub_pos.mpr (Nat.cast_lt.mpr c)

theorem certify (h : passes a b k l u q = true) : Bracket a b k l u q := by
  rw [passes,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hk,hq,ql,lu,lo,hi,neg,pos⟩ := h
  let z := (a:ℝ)/b
  have hz : 0<z := by unfold z;positivity
  have qp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have p : 1<(l:ℝ)/q := (one_lt_div qp).mpr (Nat.cast_lt.mpr ql)
  have x : (l:ℝ)/q ≤ base z k := by
    refine le_of_not_gt (fun bad => ?_)
    have v := (base_lt hz hk (zero_lt_one.trans p)).mp bad
    exact v.not_ge (sub_nonpos.mp (sign_lo hb hq lo))
  have y : base z k < (u:ℝ)/q :=
    (base_lt hz hk (div_pos (Nat.cast_pos.mpr (by omega : 0<u)) qp)).mpr (sub_pos.mp (sign_hi hb hq hi))
  have b' := p.trans_le x
  have left : k=1 ∨ cross (base z k) (k-1)<0 := by
    rcases neg with e|e
    · exact Or.inl e
    by_cases f : k=1
    · exact Or.inl f
    exact Or.inr ((cross_base (by omega : 0<k-1) b'.le y).trans (sign_cross_lo hq e))
  have right : 0<cross (base z k) k := by
    have h := sign_cross_hi hq pos
    rcases lt_or_eq_of_le x with g|g
    · exact h.trans (cross_base hk p.le g)
    exact g ▸ h
  obtain ⟨e,t⟩ := unique_winner hz hk b' left right
  exact ⟨x.trans_eq e,e.symm.trans_lt y,e,t⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
