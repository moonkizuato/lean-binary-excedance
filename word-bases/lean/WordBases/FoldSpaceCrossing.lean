module
public import WordBases.FoldSpaceFirst

/-! An adjacent comparison polynomial independent of the weight. Its successive increments are positive monomials in B and B minus one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

def cross (B : K) (k : ℕ) :=
  ((k:K)*(B-1)-1)*B^(k+1)+2*(B^2-1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cross_one (B : K) : cross B 1=B^3-2 := by
  simp only [cross,Nat.cast_one]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cross_step (B : K) (k : ℕ) :
    cross B (k+1) = cross B k + ((k:K)+1)*(B-1)^2*B^(k+1) := by
  rw [cross,cross,Nat.cast_succ,pow_succ B (k+1)]
  ring

theorem cross_index (hb : 1<B) : StrictMono (cross B) := by
  have e := sub_pos.mpr hb
  have p := zero_lt_one.trans hb
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  rw [cross_step]
  exact lt_add_of_pos_right _ (by positivity)

theorem cross_large (hb : 1<B) (h : 1 ≤ (k:K)*(B-1)) : 0 < cross B k := by
  have p := zero_lt_one.trans hb
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h) (pow_pos p _).le)
    (mul_pos (by norm_num) (sub_pos.mpr (one_lt_pow₀ hb (by decide : 2≠0))))

theorem cross_base {C : K} (hk : 0<k) (hb : 1≤B) (lt : B<C) :
    cross B k < cross C k := by
  have p := zero_lt_one.trans_le hb
  induction k,hk using Nat.le_induction with
  | base =>
    rw [cross_one,cross_one]
    exact sub_lt_sub_right (pow_lt_pow_left₀ lt p.le (by decide : 3≠0)) _
  | succ k _ ih =>
    rw [cross_step,cross_step]
    refine add_lt_add_of_lt_of_le ih ?_
    have a := sub_nonneg.mpr hb
    refine mul_le_mul ?_ (pow_le_pow_left₀ p.le lt.le _) (pow_pos p _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a (sub_le_sub_right lt.le _) _)
      (by positivity)

def residue (z B : K) (k : ℕ) := (B^k)^2 - ((k:K)*z^2*B^k+2*z^2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem residue_step (z B : K) (k : ℕ) :
    residue z B (k+1) = B^2*residue z B k + z^2*cross B k := by
  rw [residue,residue,cross,Nat.cast_succ,pow_succ B k]
  ring

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
