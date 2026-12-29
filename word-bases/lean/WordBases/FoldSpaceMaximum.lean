module
public import WordBases.FoldSpaceRoots

/-! A finite interval contains a maximizing real base, and its terminal test controls the infinite tail. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem score_strict (z : ℝ) (hk : 0<k) (hb : 0<B) (h : B<C) :
    score z B k < score z C k := by
  have a := pow_lt_pow_left₀ h hb.le hk.ne'
  have d := div_le_div_of_nonneg_left (by positivity : 0≤2*z^2) (pow_pos hb k) a.le
  unfold score
  linarith only [a,d]

theorem base_le (hz : 0<z) (hk : 0<k) (hb : 0<B) :
    base z k ≤ B ↔ (k:ℝ)*z^2*B^k+2*z^2 ≤ (B^k)^2 := by
  rw [← score_test z hb k]
  obtain ⟨p,e⟩ := base_spec hz hk
  constructor
  · intro h
    rcases lt_or_eq_of_le h with lt|eq
    · exact e.ge.trans (score_strict z hk p lt).le
    · exact eq ▸ e.ge
  intro a
  by_contra! bad
  exact ((score_strict z hk hb bad).trans_eq e).not_ge a

theorem base_lt (hz : 0<z) (hk : 0<k) (hb : 0<B) :
    base z k < B ↔ (k:ℝ)*z^2*B^k+2*z^2 < (B^k)^2 := by
  obtain ⟨p,e⟩ := base_spec hz hk
  constructor
  · intro h
    have q := e.symm.trans_lt (score_strict z hk p h)
    have r := mul_pos q (pow_pos hb k)
    rwa [score_mul z hb,sub_pos] at r
  intro a
  have g := (base_le hz hk hb).mpr a.le
  refine lt_of_le_of_ne g ?_
  rintro rfl
  exact a.ne' ((score_zero z p k).mp e)

theorem above_one (hz : 0<z) : ∃ k : ℕ, 0<k ∧ 1<base z k := by
  by_contra! h
  have t : Tests z 1 := fun n hn => (base_le hz hn zero_lt_one).mp (h n hn)
  exact lt_irrefl _ (tests_strict exists_nat_gt hz zero_lt_one t)

theorem finite_winner (hz : 0<z) :
    ∃ k : ℕ, 0<k ∧ 1<base z k ∧ Tests z (base z k) := by
  obtain ⟨i,hi,large⟩ := above_one hz
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(base z i-1))
  let N := i+j
  let S := (range (N+1)).erase 0
  have imem : i ∈ S := mem_erase.mpr ⟨hi.ne',mem_range.mpr (by unfold N;omega)⟩
  obtain ⟨k,hk,best⟩ := exists_max_image S (base z) ⟨i,imem⟩
  have kp := Nat.pos_of_ne_zero (mem_erase.mp hk).1
  have bi := best i imem
  have b := large.trans_le bi
  have hiN : 1 ≤ (N:ℝ)*(base z k-1) := by
    refine le_trans ((div_lt_iff₀ (sub_pos.mpr large)).mp hj).le ?_
    exact mul_le_mul (Nat.cast_le.mpr (by unfold N;omega : j≤N)) (sub_le_sub_right bi 1)
      (sub_pos.mpr large).le (Nat.cast_nonneg _)
  obtain ⟨m,g⟩ := pivot_exists exists_nat_gt b
  have mp := g.pos
  have cut : m≤N := by
    by_contra! h
    rcases g.left with l|l
    · unfold N at *;omega
    exact l.not_gt ((cross_large b hiN).trans_le
      ((cross_index b).monotone (by omega : N≤m-1)))
  refine ⟨k,kp,b,(single_test b g).mpr (sub_nonneg.mpr ?_)⟩
  exact (base_le hz mp (zero_lt_one.trans b)).mp
    (best m (mem_erase.mpr ⟨mp.ne',mem_range.mpr (by omega)⟩))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
