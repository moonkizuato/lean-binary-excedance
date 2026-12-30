module
public import WordBases.FoldShiftedSuffix

/-! At the first positive site account for the following double step explicitly. A second single step leaves at least two remaining positions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem residual_bound (hx : 0 ≤ x) (i t : ℕ)
    (f : ∀ q ∈ antidiagonal t, flow z (i+1) q.1 q.2 ls ≤ x) (p : State) :
    residual z i t ls p ≤ 2*x := by
  have h := mul_le_mul_of_nonneg_right (out_two (by rfl : antidiagonal t ⊆ antidiagonal t) i p) hx
  rw [sum_mul] at h
  exact le_trans (sum_le_sum (fun q a => mul_le_mul_of_nonneg_left (f q a) (oneRow_nn ..))) h

theorem two_more (h : Regime B n z) (e : i+1+ls.length=n) (c : 2 ≤ occupied ls) :
    ∀ a b, flow z (i+1) a b ls ≤ (ceiling B+6)*z^2 := by
  have k := (estimate h e).row
  obtain ⟨r,d⟩ := Nat.exists_eq_add_of_le' c
  rw [d,single] at k
  exact k

theorem front_row (h : Regime B n z) (hb : 0 < b) (e : i+1+ls.length=n)
    (c : 2 ≤ occupied ls) {q : State} (u : q ∈ antidiagonal a) :
    flow z i q.1 q.2 (b::ls) ≤
      z^2*band z (i+1) i (a+b) ls + 2*z*((ceiling B+6)*z^2) := by
  have d := row_step h.pos hb (by have := ceiling_pos B;positivity :
    0 ≤ (ceiling B+6)*z^2) (two_more h e c) q.1 q.2
  rw [mem_antidiagonal.mp u] at d
  exact d

theorem front (h : Regime B n z) (ha : 0 < a) (hb : 0 < b) (f : j+1+l=i)
    (e : i+1+ls.length=n) (c : 2 ≤ occupied ls) :
    flow z j 0 0 (a::(List.replicate l 0 ++ b::ls)) / z^2 ≤
      band z i j a (b::ls) + 2*z*band z (i+1) i (a+b) ls + 4*(ceiling B+6)*z^2 := by
  have hz := h.pos
  have nn := band_nn hz (i+1) i (a+b) ls
  have X := ceiling_pos B
  have m : 0 ≤ z^2*band z (i+1) i (a+b) ls + 2*z*((ceiling B+6)*z^2) := by positivity
  have u := residual_bound (z:=z) m j a (ls:=List.replicate l 0 ++ b::ls) (by
    intro q g
    rw [zeros,f]
    exact front_row h hb e c g) (0,0)
  have g : (0,0) ∈ antidiagonal (0:ℕ) := mem_antidiagonal.mpr rfl
  rw [split_flow z ha g,zero_add,ite_eq_left (by simp [ready] : ready j (0,0)),band_skip,f,
    div_le_iff₀ (pow_pos hz 2)]
  linarith only [mul_le_mul_of_nonneg_left u hz.le]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
