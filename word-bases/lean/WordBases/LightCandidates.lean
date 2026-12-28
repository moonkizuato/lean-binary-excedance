module
public import WordBases.LightDyadic
public import WordBases.PathRefined

/-! Exact chain count before testing the signed sum. All layer splits together form a Fibonacci total. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

def candidates (q k : ℕ) : Set (Pair k) :=
  {p | Chain 1 (q+(k+1)+1) p.1 p.2}

theorem candidate_count (q k : ℕ) :
    (candidates q k).ncard=(q+2*(k+1)).choose (2*(k+1)) := by
  let r := Fin.last (k+1)
  let N := q+(k+1)+1
  have l : floorAt r=1 := by
    have nz : r≠0 := by unfold r; simp
    simp [floorAt,nz]
  have t := marked_count N r
  rw [l,show N+(k+1)-1=q+2*(k+1) by unfold N;omega] at t
  rw [← t]
  apply Set.ncard_congr (fun p _ => (r,p))
  · intro p h
    refine ⟨?_,rfl⟩
    show Chain (floorAt r) N p.1 p.2
    rw [l];exact h
  · intro p s _ _ e
    exact congrArg Prod.snd e
  rintro ⟨s,x,y⟩ ⟨(h : Chain (floorAt s) N x y),e⟩
  change s=r at e
  subst s
  rw [l] at h
  exact ⟨(x,y),h,rfl⟩

theorem candidates_finite (q k : ℕ) : (candidates q k).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [candidate_count]
  exact (Nat.choose_pos (by omega)).ne'

theorem arrivals_le (q k : ℕ) :
    (added 0 q k).ncard ≤ (candidates q k).ncard := by
  rw [first_count]
  exact Set.ncard_le_ncard (fun _ h => h.1) (candidates_finite q k)

theorem by_light (h : q < n) :
    (candidates q (n-q-1)).ncard=(2*n-q).choose q := by
  rw [candidate_count,show q+2*(n-q-1+1)=2*n-q by omega,
    show 2*(n-q-1+1)=2*n-q-q by omega,Nat.choose_symm (show q≤2*n-q by omega)]

theorem candidate_total (n : ℕ) :
    (∑ q ∈ range n, (candidates q (n-q-1)).ncard)+1=Nat.fib (2*n+1) := by
  have f := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => i.choose j) (2*n)
  rw [Nat.fib_succ_eq_sum_choose,f,show (2*n).succ=n+(n+1) by omega,
    sum_range_add]
  have z : (∑ i ∈ range n, i.choose (2*n-i))=0 :=
    sum_eq_zero fun i hi => Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi;omega)
  rw [z,zero_add,← sum_range_reflect (fun i => (n+i).choose (2*n-(n+i))) (n+1),
    sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,add_zero,show 2*n-n=n by omega,Nat.choose_self]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  rw [by_light hq,show n+(n-q)=2*n-q by omega,show 2*n-(2*n-q)=q by omega]

theorem first_upper (n : ℕ) :
    (∑ q ∈ range n, (added 0 q (n-q-1)).ncard)+1≤Nat.fib (2*n+1) := by
  rw [← candidate_total]
  exact Nat.add_le_add_right (sum_le_sum (fun _ _ => arrivals_le _ _)) _

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
