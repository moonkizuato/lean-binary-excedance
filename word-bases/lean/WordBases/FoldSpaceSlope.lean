module
public import WordBases.FoldSpaceCriterion

/-! A discrete convexity test in the trial base. All signs are reduced to polynomial inequalities. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

def score (z B : K) (n : ℕ) := B^n-2*z^2/B^n-(n:K)*z^2

def slope (z B : K) (n : ℕ) := score z B (n+1)-score z B n

theorem score_mul (z : K) (hb : 0<B) (n : ℕ) :
    score z B n*B^n = (B^n)^2 - ((n:K)*z^2*B^n+2*z^2) := by
  rw [score,sub_mul,sub_mul,div_mul_cancel₀ _ (pow_pos hb n).ne']
  ring

theorem score_test (z : K) (hb : 0<B) (n : ℕ) :
    0 ≤ score z B n ↔ (n:K)*z^2*B^n+2*z^2 ≤ (B^n)^2 := by
  have e := score_mul z hb n
  constructor
  · intro h
    apply sub_nonneg.mp
    rw [← e]
    exact mul_nonneg h (pow_pos hb n).le
  intro h
  apply nonneg_of_mul_nonneg_left _ (pow_pos hb n)
  rw [e]
  exact sub_nonneg.mpr h

theorem slope_mul (z : K) (hb : 0<B) (n : ℕ) :
    slope z B n*B^(n+1) =
      (B-1)*(B^n*B^(n+1)+2*z^2)-z^2*B^(n+1) := by
  rw [slope,sub_mul,score_mul _ hb,pow_succ B n,← mul_assoc (score z B n),score_mul _ hb,Nat.cast_succ]
  ring

theorem second_mul (z : K) (hb : 0<B) (n : ℕ) :
    (slope z B (n+1)-slope z B n)*B^(n+2) =
      (B-1)^2*(B^n*B^(n+2)-2*z^2) := by
  rw [sub_mul,slope_mul _ hb (n+1),pow_succ B (n+1),← mul_assoc (slope z B n),slope_mul _ hb n,pow_succ B n]
  ring

theorem increasing (hb : 1<B) (small : 2*z^2 < B^2) : StrictMono (slope z B) := by
  have p := zero_lt_one.trans hb
  refine strictMono_nat_of_lt_succ (fun n => sub_pos.mp ?_)
  apply pos_of_mul_pos_left _ (pow_pos p (n+2)).le
  rw [second_mul z p]
  apply mul_pos (pow_pos (sub_pos.mpr hb) _)
  rw [← pow_add]
  exact sub_pos.mpr (small.trans_le (pow_le_pow_right₀ hb.le (by omega)))

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
