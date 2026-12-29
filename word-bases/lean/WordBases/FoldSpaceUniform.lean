module
public import WordBases.FoldSpaceMixture
public import WordBases.FoldSpaceBoundary

/-! The spacing inequalities imply a uniform exponential bound at every positive weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r k : ℕ}

theorem two_rate (h : Rate z B) (i n : ℕ) :
    flow z i i i (List.replicate n 2) ≤ B^n := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [flow_nil]
  | one =>
    rw [show List.replicate 1 2=[2] by rfl,
      at_last z (le_refl i) (le_refl i) (by omega : 2=(i-i)+(i-i)+1+1),pow_one]
    have r := h.at_one
    apply le_of_mul_le_mul_right _ h.base
    nlinarith only [r,sq_nonneg z]
  | more n ih jh =>
    rw [List.replicate_succ,List.replicate_succ,twos_recur,← List.replicate_succ]
    calc
      _ ≤ z^2*B^(n+1)+2*z^2*B^n :=
        add_le_add (mul_le_mul_of_nonneg_left (jh _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (ih _) (by positivity))
      _ = (z^2*B+2*z^2)*B^n := by rw [pow_succ];ring
      _ ≤ B^2*B^n := mul_le_mul_of_nonneg_right h.at_one (pow_nonneg h.base.le _)
      _ = _ := by rw [← pow_add,Nat.add_comm 2]

theorem upper (h : Rate z B) (v : List ℕ) : mass z v ≤ B^v.length := by
  rcases le_total z 1 with l|l
  · exact upper_low h l v
  refine (maximum_high l v).trans ?_
  rw [mass_flow]
  exact two_rate h _ _

theorem upper_fiber (h : Rate z B) (v : List ℕ) :
    (∑ p ∈ Moment.fiber v, z^(p.1.length+p.2.length)) ≤ B^v.length :=
  upper h v

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
