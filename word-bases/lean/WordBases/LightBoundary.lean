module
public import WordBases.LightFold

/-! Two complete boundary segments would contradict the unit contribution at the first position. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {x y : Fin (k+1) → ℕ}

theorem clean (x y : Fin (k+1) → ℕ) (le : b≤n)
    (small : mass (err x y) (range (n+1))≤b) :
    ∃ j, j≤b ∧ err x y j=0 := by
  by_contra! bad
  have nz : ∀ i ∈ range (b+1), err x y i≠0 :=
    fun i hi => bad i (Nat.le_of_lt_succ (mem_range.mp hi))
  have s : range (b+1) ⊆ range (n+1) := range_mono (by omega)
  have c := (size_le nz).trans ((sum_le_sum_of_subset s).trans small)
  rw [card_range] at c
  omega

theorem tail_sum (f : ℕ → ℤ) (l : j≤n) (a : f (n-j)=0)
    (p : (∑ i ∈ range (n-j+1), f i)=0) (z : (∑ i ∈ range (n+1), f i)=0) :
    (∑ i ∈ range (j+1), f (n-i))=0 := by
  rw [sum_range_succ,a,add_zero] at p
  have eq := sum_range_add f (n-j) (j+1)
  rw [show n-j+(j+1)=n+1 by omega,z,p,zero_add] at eq
  rw [← sum_range_reflect (fun i => f (n-i))]
  refine Eq.trans (sum_congr rfl (fun i hi => ?_)) eq.symm
  congr 1
  rw [mem_range] at hi
  omega

theorem boundary (h : Chain 1 (n+1) x y) (far : 2*b<n)
    (small : mass (err x y) (range (n+1))≤b) {z : ℤ} (hz : z.natAbs=1) :
    ∃ j, j≤b ∧ collapse n (adjust (err x y) z) j≠0 := by
  by_contra! vanish
  have e (i : ℕ) (hi : i ≤ b) :
      err x y i+(-1:ℤ)^n*err x y (n-i)=if i=0 then z else 0 :=
    pair_zero (by omega) (vanish _ hi)
  have last : err x y n≠ -1 := by
    intro neg
    have eq := e 0 (by omega)
    rw [before h,Nat.sub_zero,neg,ite_eq_left rfl] at eq
    rcases neg_one_pow_eq_or ℤ n with a|a <;> rw [a] at eq <;> norm_num at eq <;> omega
  obtain ⟨j,low,good⟩ := clean x y (by omega : b≤n) small
  have pos : j≠0 := by
    intro a
    rw [a,before h] at good
    contradiction
  have other : err x y (n-j)=0 := by
    have p := e j low
    rw [good,zero_add,ite_eq_right pos] at p
    exact (mul_eq_zero.mp p).resolve_left (by simp)
  have l := whole_prefix h good
  have r := tail_sum _ (show j≤n by omega) other (whole_prefix h other) (at_end h last)
  have s := sum_congr (s₁:=range (j+1)) rfl (fun i hi =>
    e i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) low))
  rw [sum_add_distrib,← mul_sum,l,r,mul_zero,add_zero,sum_ite_eq'] at s
  simp only [mem_range,Nat.zero_lt_succ,ite_true] at s
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
