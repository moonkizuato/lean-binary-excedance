module
public import WordBases.FoldSpaceGrowth

/-! An explicit family defeats any proposed exponential estimate when one integer spacing violates the quadratic test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k : ℕ}

theorem beats (arch : ∀ x : K, ∃ n : ℕ, x<n) {x : K} (hx : 0<x)
    (hz : 0<z) (hk : 0<k) (bad : x^2 < (k:K)*z^2*x+2*z^2) (M : K) :
    ∃ m : ℕ, M*x^m < blocks z k m := by
  let c := min (1:K) ((k:K)*z^2/x)
  let d := ((k:K)*z^2*x+2*z^2)/x^2
  have cp : 0<c := lt_min zero_lt_one (div_pos (by positivity) hx)
  have ci : c≤1 := min_le_left _ _
  have cs : c*x ≤ (k:K)*z^2 := (le_div_iff₀ hx).mp (min_le_right ..)
  have dp : 1<d := (lt_div_iff₀ (pow_pos hx 2)).mpr (by simpa using bad)
  have ds : d*x^2 ≤ (k:K)*z^2*x+2*z^2 :=
    (div_mul_cancel₀ _ (pow_pos hx 2).ne').le
  obtain ⟨j,hj⟩ := unbounded arch dp (M/c)
  refine ⟨2*j, lt_of_lt_of_le ?_ (multiplier hk cp.le hx ci cs dp.le ds (2*j))⟩
  rw [show 2*j/2=j by omega,mul_comm c]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ cp).mp hj) (pow_pos hx _)

theorem violation (arch : ∀ x : K, ∃ n : ℕ, x<n) (hb : 0<B)
    (hz : 0<z) (hk : 0<k) (bad : (B^k)^2 < (k:K)*z^2*B^k+2*z^2) (M : K) :
    ∃ m : ℕ, M*B^(periodic k m).length < mass z (periodic k m) := by
  let q := (k:K)*z^4
  have qp : 0<q := by unfold q;positivity
  obtain ⟨m,h⟩ := beats arch (pow_pos hb k) hz hk bad (M*B^(k+1)/q)
  refine ⟨m,lt_of_lt_of_le ?_ (periodic_lower hz.le hk m)⟩
  rw [periodic_size hk,show k*(m+1)+1=k+1+k*m by ring,pow_add,pow_mul]
  calc
    _ = q*(M*B^(k+1)/q*(B^k)^m) := by
      rw [← mul_assoc q,mul_div_cancel₀ _ qp.ne',mul_assoc]
    _ < _ := mul_lt_mul_of_pos_left h qp

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
