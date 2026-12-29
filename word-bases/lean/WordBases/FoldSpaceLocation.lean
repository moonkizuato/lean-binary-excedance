module
public import WordBases.FoldSpaceLimit

/-! The sign of each adjacent polynomial puts every maximizing spacing on one side of its index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem test_residue (hz : 0<z) (hk : 0<k) :
    0 ≤ residue z (rho z) k := sub_nonneg.mpr ((rho_spec hz).2.1 k hk)

theorem zero_iff (hz : 0<z) (hk : 0<k) (hb : 0<B) :
    residue z B k=0 ↔ base z k=B := by
  obtain ⟨p,e⟩ := base_spec hz hk
  rw [residue,sub_eq_zero,← score_zero z hb k]
  constructor
  · intro g
    rcases lt_trichotomy (base z k) B with l|l|l
    · exact ((score_strict z hk p l).ne (e.trans g.symm)).elim
    · exact l
    exact ((score_strict z hk hb l).ne (g.trans e.symm)).elim
  rintro rfl
  exact e

theorem maximizing_pivot (hz : 0<z) (hk : 0<k) (e : base z k=rho z) :
    Pivot (rho z) k := by
  have p := zero_lt_one.trans (rho_spec hz).1
  have r := (zero_iff hz hk p).mpr e
  refine ⟨hk,?_,?_⟩
  · by_cases u : k=1
    · exact Or.inl u
    right
    have q := residue_step z (rho z) (k-1)
    rw [Nat.sub_add_cancel hk,r] at q
    have a := mul_nonneg (sq_nonneg (rho z)) (test_residue hz (by omega : 0<k-1))
    apply nonpos_of_mul_nonpos_right _ (pow_pos hz 2)
    linarith only [a,q]
  have a := test_residue hz (Nat.succ_pos k)
  rw [residue_step,r,mul_zero,zero_add] at a
  exact nonneg_of_mul_nonneg_right a (pow_pos hz 2)

theorem winner_iff (hz : 0<z) (hk : 0<k) :
    base z k=rho z ↔ 1<base z k ∧ Pivot (base z k) k := by
  constructor
  · intro e
    rw [e]
    exact ⟨(rho_spec hz).1,maximizing_pivot hz hk e⟩
  rintro ⟨b,h⟩
  have p := zero_lt_one.trans b
  have r := (zero_iff hz hk p).mpr rfl
  exact le_antisymm ((spacing_formula hz).1 k hk)
    ((rho_le hz p).mpr ((single_test b h).mpr r.ge))

theorem unique_winner (hz : 0<z) (hk : 0<k) (b : 1<base z k)
    (l : k=1 ∨ cross (base z k) (k-1)<0) (r : 0<cross (base z k) k) :
    base z k=rho z ∧ ∀ j : ℕ, 0<j → base z j=rho z → j=k := by
  have h : Pivot (base z k) k := ⟨hk,l.imp_right le_of_lt,r.le⟩
  have e := (winner_iff hz hk).mpr ⟨b,h⟩
  refine ⟨e,fun j hj g => ?_⟩
  have t := maximizing_pivot hz hj g
  rw [← e] at t
  rcases lt_trichotomy j k with a|a|a
  · rcases l with f|f
    · omega
    exact (f.not_ge (t.right.trans ((cross_index b).monotone (by omega : j≤k-1)))).elim
  · exact a
  rcases t.left with f|f
  · omega
  exact (r.not_ge (((cross_index b).monotone (by omega : k≤j-1)).trans f)).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
