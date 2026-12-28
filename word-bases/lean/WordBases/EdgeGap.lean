module
public import WordBases.EdgeTransform

/-! The overlapping part of the two binomial rows contains no signed unit.
The short row d=2 requires keeping track of the sign. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

private theorem half_mono {a b : ℕ} (ab : a≤b) (cap : b≤d/2) :
    d.choose a ≤ d.choose b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem half_gap {a b : ℕ} (big : 3≤d) (ab : a<b) (cap : b≤d/2) :
    d.choose a + 2 ≤ d.choose b := by
  refine le_trans ?_ (half_mono (show a+1≤b by omega) cap)
  by_cases z : a=0
  · simpa [z] using (show 1+2≤d from big)
  have low : d ≤ d.choose a := by
    simpa using half_mono (show 1≤a by omega) (show a≤d/2 by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0<a+1 by omega)
  rw [Nat.choose_succ_right_eq]
  calc
    _ = d.choose a * (a+1) + 2*(a+1) := Nat.add_mul _ _ _
    _ ≤ d.choose a * (a+1) + d.choose a := by omega
    _ = d.choose a * (a+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem choose_gap (big : 3≤d) {a b : ℕ} (ha : a≤d) (hb : b≤d) :
    d.choose a=d.choose b ∨ d.choose a+2≤d.choose b ∨ d.choose b+2≤d.choose a := by
  have fold (i : ℕ) (e : i≤d) : d.choose i=d.choose (min i (d-i)) := by
    rcases le_total i (d-i) with t|t
    · rw [min_eq_left t]
    rw [min_eq_right t,Nat.choose_symm e]
  rw [fold a ha,fold b hb]
  rcases lt_trichotomy (min a (d-a)) (min b (d-b)) with t|t|t
  · exact .inr (.inl (half_gap big t (by omega)))
  · exact .inl (by rw [t])
  exact .inr (.inr (half_gap big t (by omega)))

theorem overlap (hp : 0<w) (hw : w≤u) (hu : u≤d) :
    (score d w u).natAbs ≠ 1 := by
  by_cases big : 3≤d
  · have q := choose_gap big (show u-w≤d by omega) hu
    have a := Nat.choose_pos (show u-w≤d by omega)
    have b := Nat.choose_pos hu
    rw [score,band,ite_eq_left hw]
    rcases neg_one_pow_eq_or ℤ w with e|e <;> rw [e] <;>
      simp only [one_mul,neg_mul] <;> omega
  interval_cases d <;> interval_cases u <;> interval_cases w <;> decide

/-- A light node w always gives a hole d+w. A node beyond d also
allows the other two ends of the nonoverlapping intervals. -/
def Hit (d w u : ℕ) : Prop := u=d+w ∨ (d<w ∧ (u=w ∨ u=d))

theorem score_iff (hd : 0<d) (hp : 0<w) (hu : 0<u) :
    (score d w u).natAbs=1 ↔ Hit d w u := by
  by_cases lt : u<w
  · simp only [score,band,ite_eq_right (not_le.mpr lt),Nat.cast_zero,mul_zero,zero_sub,
      Int.natAbs_neg,Int.natAbs_natCast,Nat.choose_eq_one_iff,Hit]
    omega
  by_cases le : u≤d
  · have e := overlap hp (le_of_not_gt lt) le
    unfold Hit
    omega
  have z := Nat.choose_eq_zero_of_lt (not_le.mp le)
  rw [score,band,ite_eq_left (le_of_not_gt lt),z,Nat.cast_zero,sub_zero,Int.natAbs_mul,
      Int.natAbs_pow,Int.natAbs_natCast]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,Nat.choose_eq_one_iff,Hit]
  omega

end WordBases.Pieces.WindowPoly.Edge
