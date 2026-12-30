module
public import WordBases.FoldDiluteGroups

/-! An elementary bound for changes of the finite class maxima on the unit interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

theorem power_change (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    y^k-x^k ≤ (k:ℝ)*(y-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_right (pow_le_one₀ (hx.trans e) hy : y^k ≤ 1)
      (sub_nonneg.mpr e)
    have b : 0 ≤ y^k-x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx e k)
    have c := mul_le_mul_of_nonneg_right (e.trans hy) b
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [a,c,ih]

def weightSlope (ls : List ℕ) : ℝ :=
  ∑ p ∈ fiber ls, ((p.1.length+p.2.length:ℕ):ℝ)

theorem mass_change (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) (ls : List ℕ) :
    mass x ls ≤ mass y ls ∧ mass y ls-mass x ls ≤ weightSlope ls*(y-x) := by
  constructor
  · exact sum_le_sum (fun p _ => pow_le_pow_left₀ hx e _)
  rw [mass,mass,← sum_sub_distrib,weightSlope,sum_mul]
  exact sum_le_sum (fun _ _ => power_change hx e hy _)

theorem bestAt_change (a : (group n r).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      bestAt n r x ≤ bestAt n r y ∧ bestAt n r y-bestAt n r x ≤ C*(y-x) := by
  obtain ⟨ls,_,maximal⟩ := exists_max_image _ weightSlope a
  have h : 0 ≤ weightSlope ls := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨weightSlope ls+1,by positivity,fun x y hx e hy => ?_⟩
  obtain ⟨qx,u,pu,ex⟩ := bestAt_spec a x
  obtain ⟨qy,v,pv,ey⟩ := bestAt_spec a y
  refine ⟨ex.ge.trans (((mass_change hx e hy u).1).trans (qy _ pu)),?_⟩
  have q := (mass_change hx e hy v).2
  have p := mul_le_mul_of_nonneg_right (maximal v pv) (sub_nonneg.mpr e)
  linarith only [p,q,e,ey,qx v pv]

theorem intermediate (a : (group n r).Nonempty) (b : (group n k).Nonempty)
    (hx : 0 < x) (e : x < y) (hy : y ≤ 1)
    (l : bestAt n k x < bestAt n r x) (u : bestAt n r y < bestAt n k y) :
    ∃ z, x < z ∧ z < y ∧ bestAt n r z=bestAt n k z := by
  obtain ⟨C,p,f⟩ := bestAt_change b
  obtain ⟨_,_,g⟩ := bestAt_change a
  let D := fun w : ℝ => bestAt n k (x+w)-bestAt n r (x+w)
  have q : D 0 < 0 := by simpa [D] using sub_neg.mpr l
  have t : 0 < D (y-x) := by simpa [D] using sub_pos.mpr u
  have w (s v : ℝ) (hs : 0 ≤ s) (d : s ≤ v) (hv : v ≤ y-x) :
      D v-D s ≤ C*(v-s) := by
    have f' := (f (x+s) (x+v) (by linarith) (by linarith) (by linarith)).2
    have g' := (g (x+s) (x+v) (by linarith) (by linarith) (by linarith)).1
    unfold D
    linarith only [f',g']
  obtain ⟨z,hz,small,eq⟩ := SparseEnds.zero_between p (sub_pos.mpr e) q t w
  exact ⟨x+z,by linarith,by linarith,(sub_eq_zero.mp eq).symm⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
