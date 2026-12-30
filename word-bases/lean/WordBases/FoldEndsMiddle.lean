module
public import WordBases.FoldEndsTriple

/-! The part of each boundary profile that permits a double middle step. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

abbrev outside (i : ℕ) (p : State) :=
  ¬ready i p ∧ (p.1 ≤ i ∨ p.2 ≤ i)

def inside (z : ℝ) (i a : ℕ) :=
  ∑ p ∈ antidiagonal a, if ready i p then border z 0 p else 0

def fringe (z : ℝ) (i a : ℕ) :=
  ∑ p ∈ antidiagonal a, if outside i p then border z 0 p else 0

theorem inside_nn (hz : 0 < z) (i a : ℕ) : 0 ≤ inside z i a :=
  sum_nonneg (fun _ _ => ite_nonneg (border_nn hz ..) le_rfl)

theorem inside_eq (z : ℝ) (ha : 0 < a) (e : a ≤ i) : inside z i a=rate z a := by
  rw [inside,← border_sum z ha]
  refine sum_congr rfl (fun p hp => ite_eq_left ?_)
  have := mem_antidiagonal.mp hp
  unfold ready
  omega

theorem inside_short (z : ℝ) (e : i < a) : inside z i a ≤ (i:ℝ)*z^2 := by
  have f : #{p ∈ antidiagonal a | ready i p} ≤ i := by
    conv_rhs => rw [← card_range i]
    refine card_le_card_of_injOn (fun p => i-p.1) ?_ ?_
    · intro p hp
      simp only [mem_coe,mem_filter,mem_antidiagonal,ready,mem_range] at hp ⊢
      omega
    intro p hp q hq he
    simp only [mem_coe,mem_filter,mem_antidiagonal,ready] at hp hq
    dsimp at he
    exact Prod.ext (by omega) (by omega)
  rw [inside,← sum_filter]
  calc
    _ = ∑ _p ∈ antidiagonal a with ready i _p, z^2 := by
      refine sum_congr rfl (fun p hp => ?_)
      simp only [mem_filter,mem_antidiagonal,ready] at hp
      rw [border_eq z (by omega),ite_eq_right (by unfold outerPoint;omega)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f) (sq_nonneg z)

theorem half_frame (z : ℝ) (e : i < a) :
    (∑ p ∈ antidiagonal a, if p.1 ≤ i then border z 0 p else 0) = (i:ℝ)*z^2+z := by
  rw [← sum_filter]
  calc
    _ = ∑ x ∈ range (i+1), ((if x=0 then z-z^2 else 0)+z^2) := by
      refine sum_bij' (fun p _ => p.1) (fun x _ => (x,a-x)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
      · intro p hp
        simp only [mem_filter,mem_range] at hp ⊢
        omega
      · intro x hx
        simp only [mem_range,mem_filter,mem_antidiagonal] at hx ⊢
        omega
      · intro p hp
        simp only [mem_filter,mem_antidiagonal] at hp
        exact Prod.ext rfl (by dsimp;omega)
      · intro p hp
        simp only [mem_filter,mem_antidiagonal] at hp
        have g : outerPoint p ↔ p.1=0 := by unfold outerPoint;omega
        rw [border_eq z (by omega)]
        simp only [g]
        split <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
      simp
      ring


theorem other_half (z : ℝ) (e : i < a) :
    (∑ p ∈ antidiagonal a, if p.2 ≤ i then border z 0 p else 0) = (i:ℝ)*z^2+z := by
  rw [← half_frame z e]
  have g (p : State) (hp : p ∈ antidiagonal a) : p.swap ∈ antidiagonal a := by
    rw [mem_antidiagonal] at hp ⊢
    exact (Nat.add_comm ..).trans hp
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) g g
    (fun _ _ => rfl) (fun _ _ => rfl) (fun p hp => ?_)
  have h := mem_antidiagonal.mp hp
  rw [border_eq z (by omega : 0 < p.1+p.2),border_eq z (by dsimp;omega : 0 < p.swap.1+p.swap.2)]
  simp only [Prod.fst_swap,Prod.snd_swap,outerPoint,or_comm]

theorem fringe_eq (z : ℝ) (e : i < a) :
    2*inside z i a + fringe z i a = 2*((i:ℝ)*z^2+z) := by
  rw [two_mul ((i:ℝ)*z^2+z),← half_frame z e]
  nth_rw 2 [half_frame z e]
  rw [← other_half z e,inside,fringe,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  by_cases l : p.1 ≤ i <;> by_cases r : p.2 ≤ i <;> simp [outside,ready,l,r,two_mul]

theorem inside_le (hz : 0 < z) (low : z ≤ 1) (ha : 0 < a) (i : ℕ) :
    inside z i a ≤ rate z i := by
  rcases le_or_gt a i with h|h
  · rw [inside_eq z ha h]
    exact rate_le hz h
  unfold rate
  linarith [inside_short z h,mul_le_mul_of_nonneg_right low hz.le]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
