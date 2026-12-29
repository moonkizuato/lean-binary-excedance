module
public import WordBases.FoldSpaceMinimum

/-! A tight quadratic and its predecessor control the curvature everywhere. This removes a separate first-spacing test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

theorem score_zero (z : K) (hb : 0<B) (k : ℕ) :
    score z B k = 0 ↔ (B^k)^2 = (k:K)*z^2*B^k+2*z^2 := by
  have p := pow_pos hb k
  rw [← sub_eq_zero (a:=(B^k)^2),← score_mul z hb k,mul_eq_zero]
  exact (or_iff_left p.ne').symm

theorem power_budget (hb : 1<B) (hn : 0<n) (line : (n:K)*B ≤ n+1) :
    2*B^n ≤ ((n:K)+1)*B := by
  have p := zero_lt_one.trans hb
  induction n,hn using Nat.le_induction with
  | base => simp;ring_nf;exact le_rfl
  | succ n _ ih =>
    rw [Nat.cast_succ] at line ⊢
    have a := ih (by linarith only [line,hb])
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right a p.le,mul_le_mul_of_nonneg_right line p.le]

theorem predecessor_line (hz : 0<z) (hb : 1<B)
    (lo : 0 ≤ score z B n) (eq : score z B (n+1) = 0) :
    (n:K)*B < n+1 := by
  have p := zero_lt_one.trans hb
  have a := mul_le_mul_of_nonneg_right ((score_test z p n).mp lo) (sq_nonneg B)
  have b := (score_zero z p (n+1)).mp eq
  rw [Nat.cast_succ,pow_succ B n] at b
  by_contra! bad
  have u := mul_le_mul_of_nonneg_right bad (by positivity : 0 ≤ z^2*B^n*B)
  have v := mul_lt_mul_of_pos_left (one_lt_pow₀ hb (by decide : 2≠0)) (pow_pos hz 2)
  linarith only [a,b,u,v]

theorem tight_small (hz : 0<z) (hb : 1<B) (hk : 0<k)
    (eq : score z B k=0) (prev : k=1 ∨ 0 ≤ score z B (k-1)) : 2*z^2 < B^2 := by
  have p := zero_lt_one.trans hb
  have b := (score_zero z p k).mp eq
  rcases prev with rfl|lo
  · simp only [pow_one,Nat.cast_one,one_mul] at b
    linarith only [b,mul_pos (pow_pos hz 2) p]
  cases k with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel] at lo
    by_cases u : n=0
    · subst n
      norm_num at b
      linarith only [b,mul_pos (pow_pos hz 2) p]
    have f := power_budget hb (Nat.pos_of_ne_zero u) (predecessor_line hz hb lo eq).le
    have g : ((n:K)+1)*z^2 < B^(n+1) := by
      apply lt_of_mul_lt_mul_right _ (pow_pos p (n+1)).le
      rw [Nat.cast_succ] at b
      linarith only [b,pow_pos hz 2]
    apply lt_of_mul_lt_mul_right _ (pow_pos p (n+1)).le
    rw [pow_succ B n] at g ⊢
    linarith only [mul_lt_mul_of_pos_right g (pow_pos p 2),
      mul_le_mul_of_nonneg_right f (by positivity : 0≤z^2*B)]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
