module
public import WordBases.FoldAdvanceBounds

/-! One set of exceptions works simultaneously for all requested ranks. Count every length below the cubic condition as an exception. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

variable {M : ℕ}

def initial (k M : ℕ) := Icc 1 (min M (size k-1))

def excluded (k M : ℕ) := initial k M ∪ missed k M

theorem initial_sq (hk : 2 ≤ k) (M : ℕ) :
    #(initial k M)^2 ≤ 144*(k+2)^7*M := by
  have t : 32768 ≤ 144*(k+2)^4 := by
    have h := Nat.pow_le_pow_left (by omega : 4 ≤ k+2) 4
    linarith only [h]
  have u : size k-1 ≤ 144*(k+2)^7 := by
    rw [size,Nat.add_sub_cancel]
    exact le_trans (by exact le_of_eq (by ring) : (32*(k+2))^3 ≤ 32768*(k+2)^3)
      ((Nat.mul_le_mul_right _ t).trans_eq (by ring))
  rw [initial,Nat.card_Icc,Nat.add_sub_cancel,sq]
  exact Nat.mul_le_mul ((min_le_right _ _).trans u) (min_le_left _ _)

theorem combine (A B D : ℕ) (a : A^2 ≤ 144*D) (b : B^2 ≤ 32400*D) :
    (A+B)^2 ≤ 36864*D := by
  have t : 30*A*B ≤ 225*A^2+B^2 := by
    exact_mod_cast (show 30*(A:ℝ)*B ≤ 225*(A:ℝ)^2+(B:ℝ)^2 by
      linarith only [sq_nonneg (15*(A:ℝ)-B)])
  linarith only [t,a,b]

theorem excluded_sq (hk : 2 ≤ k) (e : 0 < M) :
    #(excluded k M)^2 ≤ 36864*(k+2)^7*M := by
  have a := initial_sq hk M
  have b := missed_sq k e
  rw [mul_assoc] at a b ⊢
  exact (Nat.pow_le_pow_left (card_union_le _ _) 2).trans (combine _ _ _ a b)

theorem outside (e : n ≤ M) (g : 0 < n) (h : n ∉ excluded k M) :
    size k ≤ n ∧ ∀ r : ℕ, 2 ≤ r → r ≤ k → Separated n r := by
  have a : size k ≤ n := by
    by_contra! bad
    apply h
    exact mem_union_left _ (mem_Icc.mpr ⟨g,le_min e (by omega)⟩ : n ∈ initial k M)
  refine ⟨a,fun r hr u => ?_⟩
  by_contra bad
  apply h
  exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,u⟩,
    mem_exceptions.mpr ⟨(size_mono u).trans a,e,bad⟩⟩ : n ∈ missed k M)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
