module
public import WordBases.FoldShiftedFront

/-! For a winning rank at least three, the normalized mass lies below the branch with both endpoint shifts up to a quadratic error. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def errorUpper (B r : ℕ) := fee B r+4*(ceiling B+6)

theorem errorUpper_pos (B r : ℕ) : 0 < errorUpper B r := by
  unfold errorUpper
  have := fee_nn B r
  have := ceiling_pos B
  positivity

theorem start_large (p : Fine B n z) (ha : 0 < a) (e : j+1+ls.length=n)
    (hr : 2 ≤ occupied ls) (f : 2 ≤ flow z j 0 0 (a::ls)/z^2) :
    1 ≤ band z (j+1) j a ls := by
  have hz := p.pos
  have u := row_step p.pos ha (by have := ceiling_pos B;positivity :
    0 ≤ (ceiling B+6)*z^2) (two_more p.toRegime e hr) 0 0
  rw [zero_add,zero_add] at u
  change flow z j 0 0 (a::ls) ≤ z^2*band z (j+1) j a ls + _ at u
  have q : cost B*z < 1 := by
    linarith only [p.tiny,mul_le_mul_of_nonneg_right (one_le_ceiling B)
      (mul_pos (cost_pos B) hz).le]
  unfold cost at q
  have t : 2*z*(ceiling B+6) ≤ 1 := by
    linarith only [q,mul_nonneg (sq_nonneg (ceiling B)) hz.le]
  rw [le_div_iff₀ (pow_pos hz 2)] at f
  apply le_of_mul_le_mul_left _ (pow_pos hz 2)
  linarith only [u,f,mul_le_mul_of_nonneg_right t (sq_nonneg z)]

theorem upper (p : Fine B n z) (hn : 2 ≤ n) (hr : 3 ≤ r)
    (w : Wins n z r) :
    peak z n/z^2 ≤ term (scaled n z+4*z) r+errorUpper B r*z^2 := by
  obtain ⟨v,g,f,d⟩ := w
  have hz := p.pos
  have c := index_bound p.toSmall hn g f d (by omega)
  have floor : 2 ≤ peak z n/z^2 := le_trans
    (le_add_of_nonneg_right (scaled_nonneg (by omega : 1 ≤ n) z)) (end_floor hz hn)
  obtain ⟨j,a,ys,ha,dy,rfl⟩ := extract d
  simp only [List.length_append,List.length_replicate,List.length_cons] at g
  rw [mass_flow,zeros,zero_add] at f
  have big := start_large p ha (ls:=ys) (j:=j) (by omega) (by omega) (by rw [f];exact floor)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
  obtain ⟨l,b,ls,hb,dl,rfl⟩ := extract dy
  simp only [List.length_append,List.length_replicate,List.length_cons] at g
  rw [band_skip] at big
  let i := j+1+l
  have e : i+1+ls.length=n := by unfold i;omega
  have a₁ := suffix p hb (by unfold i;omega : j < i) e dl ((budget_cap c).trans big)
  have a₂ := a₁ (2*z) (by positivity) le_rfl
  have h := front p.toRegime ha hb (by rfl : j+1+l=i) e (by omega : 2 ≤ occupied ls)
  rw [f] at h
  have u := term_le (by have := distance_nonneg z (show j < n by omega); positivity :
      0 ≤ SparseEnds.distance z n j+2*z+2*z)
    (by linarith only [below_scaled z n j] : SparseEnds.distance z n j+2*z+2*z ≤ scaled n z+4*z) (m+1)
  unfold errorUpper
  linarith only [h,u,a₂,mul_nonneg (reserve_pos B).le (debt_nn z a j i)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
