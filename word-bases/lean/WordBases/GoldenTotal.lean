module
public import WordBases.GoldenPin

/-! Summing the independent choices. One factor is a parity half of a binomial row, the other is a Fibonacci number. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

theorem odd_sum (a n : ℕ) :
    (∑ m ∈ range a, (n+1).choose (2*m+1))=∑ j ∈ range (2*a), n.choose j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1)=2*a+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      ih,Nat.choose_succ_succ',add_assoc]

theorem outside_sum (h : 2≤a) :
    (∑ m ∈ range a, (a-1).choose (2*m+1))=2^(a-2) := by
  rw [show a-1=a-2+1 by omega,odd_sum,
    show 2*a=(a-2+1)+(a+1) by omega,sum_range_add,Nat.sum_range_choose]
  rw [sum_eq_zero (f:=fun i => (a-2).choose (a-2+1+i))
    (fun i _ => Nat.choose_eq_zero_of_lt (by omega)),add_zero]

theorem inside_sum (h : 0<U) :
    (∑ d ∈ range U, (U+d).choose (2*d+1))=Nat.fib (2*U) := by
  have eq := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => i.choose j) (2*U-1)
  have f := (Nat.fib_succ_eq_sum_choose (2*U-1)).trans eq
  rw [show 2*U-1+1=2*U by omega,show (2*U-1).succ=U+U by omega,sum_range_add] at f
  have z : (∑ i ∈ range U, i.choose (2*U-1-i))=0 :=
    sum_eq_zero fun i hi => Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi;omega)
  rw [z,zero_add] at f
  refine Eq.trans ?_ f.symm
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  rw [show 2*U-1-(U+d)=(U+d)-(2*d+1) by omega,
    Nat.choose_symm (show 2*d+1≤U+d by omega)]

theorem double_sum (t : ℕ) :
    (∑ m ∈ range (start t), ∑ d ∈ range (free t), weightAt t m d)=
      2^(start t-2)*Nat.fib (2*free t) := by
  simp only [weightAt,← mul_sum,← sum_mul]
  rw [outside_sum (bounds t).1,inside_sum (bounds t).2.2.1]

theorem room (t : ℕ) : 2*(start t+free t)+11 ≤ row t := by
  have e := (bridge_id t).2
  have b : 5≤zLen t := by unfold zLen base;nlinarith
  have w := mid t
  omega

noncomputable def totalNew (n : ℕ) := ∑ k ∈ range n, (added 0 (n-(k+1)) k).ncard

theorem col (t m : ℕ) (hm : m < start t) :
    (∑ d ∈ range (free t), weightAt t m d) ≤
      ∑ k ∈ range (row t), #(group t (row t-(k+1)) k m) := by
  let h := fun d => splitSize m d
  have sub : (range (free t)).image h ⊆ range (row t) := by
    intro j hj
    obtain ⟨d,g,rfl⟩ := mem_image.mp hj
    rw [mem_range] at g ⊢
    unfold h
    rw [splitSize_eq]
    have := room t
    omega
  have inj : Set.InjOn h (range (free t)) := by
    intro a _ b _ eq
    unfold h at eq
    rw [splitSize_eq,splitSize_eq] at eq
    omega
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_image inj]
  refine sum_le_sum (fun d hd => ?_)
  have l := mem_range.mp (sub (mem_image_of_mem h hd))
  exact group_lower (Nat.sub_add_cancel l)

theorem fibonacci (t : ℕ) : 2^(start t-2)*Nat.fib (2*free t) ≤ totalNew (row t) := by
  rw [← double_sum,totalNew]
  have upper := sum_le_sum (s:=range (start t)) (fun m hm => col t m (mem_range.mp hm))
  rw [sum_comm (s:=range (start t)) (t:=range (row t))] at upper
  exact upper.trans (sum_le_sum (fun k _ => group_le _ _ _ _))

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
