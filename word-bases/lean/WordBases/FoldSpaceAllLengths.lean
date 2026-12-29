module
public import WordBases.FoldSpaceConcatenation

/-! A reversed test supplies a uniform positive multiple of B to the length. The prescribed vectors use a periodic block and a short tail of twos. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

def Attains (z B : K) : Prop :=
  ∃ c : K, 0<c ∧ ∀ n : ℕ, ∃ v : List ℕ, v.length=n ∧ c*B^n ≤ mass z v

theorem lower_blocks (hz : 0<z) (hb : 0<B) (hk : 0<k)
    (hit : (B^k)^2 ≤ (k:K)*z^2*B^k+2*z^2) :
    ∃ c : K, 0<c ∧ c≤1 ∧ ∀ m : ℕ, c*B^(periodic k m).length ≤ mass z (periodic k m) := by
  let x := B^k
  let d := min (1:K) ((k:K)*z^2/x)
  have xp : 0<x := pow_pos hb k
  have dp : 0<d := lt_min zero_lt_one (div_pos (by positivity) xp)
  have cs : d*x ≤ (k:K)*z^2 := (le_div_iff₀ xp).mp (min_le_right ..)
  let a := (k:K)*z^4
  have ap : 0<a := by unfold a;positivity
  let c := min (1:K) (a*d/B^(k+1))
  have cp : 0<c := lt_min zero_lt_one (div_pos (mul_pos ap dp) (pow_pos hb _))
  have bound : c*B^(k+1) ≤ a*d := (le_div_iff₀ (pow_pos hb _)).mp (min_le_right ..)
  refine ⟨c,cp,min_le_left _ _,fun m => le_trans ?_ (periodic_lower hz.le hk m)⟩
  rw [periodic_size hk,show k*(m+1)+1=k+1+k*m by ring,pow_add,pow_mul,← mul_assoc]
  have low := multiplier hk dp.le xp (min_le_left ..) cs (le_refl (1:K))
    (by rw [one_mul];exact hit) m
  rw [one_pow,mul_one] at low
  refine le_trans (mul_le_mul_of_nonneg_right bound (pow_pos xp m).le) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left low ap.le

theorem lower_tail (hz : 0<z) (hb : 0<B) (k : ℕ) :
    ∃ d : K, 0<d ∧ ∀ r : ℕ, r ≤ k → d*B^r ≤ mass z (List.replicate r 2) := by
  let s := min (1:K) (z^2/B)
  have sp : 0<s := lt_min zero_lt_one (div_pos (pow_pos hz 2) hb)
  refine ⟨s^k,pow_pos sp _,fun r h => le_trans ?_ (padding hz.le r)⟩
  have a := pow_le_pow_of_le_one sp.le (show s≤1 from min_le_left ..) h
  refine le_trans (mul_le_mul_of_nonneg_right a (pow_pos hb r).le) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_pos sp hb).le ((le_div_iff₀ hb).mp (min_le_right ..)) _

theorem lengths (hk : 0<k) (large : k<n) :
    ∃ m r : ℕ, r≤k ∧ n=(periodic k m).length+r := by
  let j := n-(k+1)
  refine ⟨j/k,j%k,(Nat.mod_lt j hk).le,?_⟩
  have h := Nat.mod_add_div j k
  rw [periodic_size hk,Nat.mul_succ]
  unfold j at *
  omega

theorem attain (hz : 0<z) (hb : 0<B) (hk : 0<k)
    (hit : (B^k)^2 ≤ (k:K)*z^2*B^k+2*z^2) : Attains z B := by
  obtain ⟨c,cp,cl,b⟩ := lower_blocks hz hb hk hit
  obtain ⟨d,dp,t⟩ := lower_tail hz hb k
  refine ⟨c*d,mul_pos cp dp,fun n => ?_⟩
  rcases le_or_gt n k with e|e
  · refine ⟨List.replicate n 2,List.length_replicate,le_trans ?_ (t n e)⟩
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) cl
  obtain ⟨m,r,u,rfl⟩ := lengths hk e
  refine ⟨periodic k m ++ List.replicate r 2,by simp,le_trans ?_ (concatenate hz.le ..)⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (b m) (t r u) (by positivity) ((by positivity : 0≤c*B^_).trans (b m))

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
