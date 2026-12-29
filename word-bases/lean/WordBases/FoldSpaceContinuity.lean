module
public import WordBases.FoldSpaceLocation

/-! A one-sided Lipschitz bound for the crossing polynomial on the part of the interval where its sign is nonpositive. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def lip (k : ℕ) : ℝ := (k:ℝ)*2^(k+1)+8

theorem lip_pos (k : ℕ) : 0<lip k := by unfold lip;positivity

theorem cross_gap (a : 1≤B) (b : B≤C) (c : C≤2) (h : cross B k≤0) :
    cross C k - cross B k ≤ lip k*(C-B) := by
  have p := zero_lt_one.trans_le a
  have d : (k:ℝ)*(B-1)-1 ≤ 0 := by
    have q := pow_le_pow_left₀ zero_le_one a 2
    rw [one_pow] at q
    apply nonpos_of_mul_nonpos_left _ (pow_pos p (k+1))
    unfold cross at h
    linarith only [q,h]
  have r := mul_nonpos_of_nonpos_of_nonneg d
    (sub_nonneg.mpr (pow_le_pow_left₀ p.le b (k+1)))
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.le.trans b) c (k+1))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr b))
  have u : C+B≤4 := by linarith only [b,c]
  have w := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr b)
  unfold cross lip
  linarith only [r,v,w]

theorem cross_two (hk : 0<k) : 0<cross (2:ℝ) k := by
  refine cross_large (by norm_num) ?_
  rw [show (2:ℝ)-1=1 by norm_num,mul_one]
  exact_mod_cast hk

theorem cross_point (hk : 0<k) : ∃ B : ℝ, 1<B ∧ B<2 ∧ cross B k=0 := by
  let S := {x : ℝ | 1≤x ∧ x≤2 ∧ cross x k≤0}
  have one : (1:ℝ) ∈ S := ⟨le_rfl,by norm_num,by norm_num [cross]⟩
  have cap : (2:ℝ) ∈ upperBounds S := fun _ g => g.2.1
  obtain ⟨B,h⟩ := Real.exists_isLUB ⟨1,one⟩ ⟨2,cap⟩
  have p : 1≤B := h.1 one
  have q : B≤2 := h.2 cap
  have lp := lip_pos k
  have nonpos : cross B k≤0 := by
    by_contra! bad
    have r := div_pos bad lp
    obtain ⟨x,hx,l,u⟩ := h.exists_between (sub_lt_self B r)
    have v := cross_gap hx.1 u q hx.2.2
    have w := (lt_div_iff₀ lp).mp (show B-x<cross B k/lip k by linarith only [l])
    linarith only [v,w,hx.2.2]
  have lt : B<2 := lt_of_le_of_ne q (by
    rintro rfl
    exact nonpos.not_gt (cross_two hk))
  have eq : cross B k=0 := by
    refine le_antisymm nonpos ?_
    by_contra! bad
    let d := min (2-B) (-cross B k/lip k)
    have dp : 0<d := lt_min (sub_pos.mpr lt) (div_pos (neg_pos.mpr bad) lp)
    have le : B+d≤2 := by linarith only [show d≤2-B from min_le_left ..]
    have w := (le_div_iff₀ lp).mp (show d≤-cross B k/lip k from min_le_right ..)
    have g := cross_gap p (le_add_of_nonneg_right dp.le) le nonpos
    have mem : B+d ∈ S := ⟨by linarith only [p,dp],le,by linarith only [g,w]⟩
    exact (h.1 mem).not_gt (lt_add_of_pos_right _ dp)
  refine ⟨B,lt_of_le_of_ne p ?_,lt,eq⟩
  rintro rfl
  norm_num [cross] at eq

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
