module
public import WordBases.LightBudget

/-! Fold the two ends of a Pascal row into one. The center of an even row is counted just once. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

def side (n j : ℕ) := min j (n-j)

def collapse (n : ℕ) (f : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range (n+1), if side n i=j then f i else 0

theorem side_mem (n i : ℕ) : side n i ∈ range (n/2+1) := by
  rw [mem_range]
  unfold side
  omega

theorem value_side (hi : i≤n) : n.choose (side n i)=n.choose i := by
  unfold side
  rcases le_total i (n-i) with l|l
  · rw [min_eq_left l]
  rw [min_eq_right l,Nat.choose_symm hi]

theorem collapse_sum (n : ℕ) (f : ℕ → ℤ) :
    sumAt n (collapse n f) (range (n/2+1))=sumAt n f (range (n+1)) := by
  unfold sumAt collapse
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_ite_eq,ite_eq_left (side_mem n i),value_side (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem collapse_mass (n : ℕ) (f : ℕ → ℤ) :
    mass (collapse n f) (range (n/2+1))≤mass f (range (n+1)) := by
  unfold mass collapse
  apply le_trans (sum_le_sum (fun j _ => Int.natAbs_sum_le (range (n+1))
    (fun i => if side n i=j then f i else 0)))
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl (fun i hi => ?_))
  have e (j : ℕ) : (if side n i=j then f i else 0).natAbs =
      if side n i=j then (f i).natAbs else 0 := by split <;> simp
  simp_rw [e]
  rw [sum_ite_eq,ite_eq_left (side_mem n i)]

theorem collapse_pair (h : 2*j<n) (f : ℕ → ℤ) : collapse n f j=f j+f (n-j) := by
  have join (i : ℕ) (hi : i∈range (n+1)) :
      (if side n i=j then f i else 0) =
      (if i=j then f i else 0)+(if i=n-j then f i else 0) := by
    rw [mem_range] at hi
    unfold side
    split_ifs <;> omega
  unfold collapse
  rw [sum_congr rfl join,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [show j<n+1 by omega,show n-j<n+1 by omega]

theorem reflect_sign (hj : j≤n) : (-1:ℤ)^(n-j) = (-1:ℤ)^j*(-1:ℤ)^n := by
  have e : (-1:ℤ)^j*(-1:ℤ)^j=1 := by
    rw [← mul_pow];norm_num
  conv => rhs;arg 2;rw [← Nat.add_sub_of_le hj,pow_add]
  rw [← mul_assoc,e,one_mul]

theorem pair_zero (h : 2*j<n) {f : ℕ → ℤ} {z : ℤ}
    (zero : collapse n (adjust f z) j=0) :
    f j+(-1:ℤ)^n*f (n-j)=if j=0 then z else 0 := by
  rw [collapse_pair h] at zero
  unfold adjust at zero
  rw [reflect_sign (by omega),ite_eq_right (show n-j≠0 by omega),sub_zero] at zero
  by_cases eq : j=0
  · subst j
    simp only [pow_zero,one_mul,ite_true] at zero ⊢
    omega
  rw [ite_eq_right eq] at zero ⊢
  have ne : (-1:ℤ)^j≠0 := by simp
  rw [sub_zero,mul_assoc,← mul_add] at zero
  exact (mul_eq_zero.mp zero).resolve_left ne

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
