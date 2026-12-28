module
public import WordBases.SpareEnds

/-! The product bounds exclude a span of twice the width. For the i-th
interior point one of the two distances is at least half the span. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

private theorem distance_le {i j x : ℕ} (lo : i≤x) (hi : j≤M-x) (cap : x≤M)
    (big : 2*(i+j)≤M) : 2*(i*j) ≤ x*(M-x) := by
  rcases le_total x (M-x) with a|a
  · have e : 2*j ≤ M-x ∨ 2*i ≤ x := by omega
    rcases e with b|b
    · rw [mul_left_comm];exact Nat.mul_le_mul lo b
    rw [← mul_assoc];exact Nat.mul_le_mul b hi
  have e : 2*j ≤ M-x ∨ 2*i ≤ x := by omega
  rcases e with b|b
  · rw [mul_left_comm];exact Nat.mul_le_mul lo b
  rw [← mul_assoc];exact Nat.mul_le_mul b hi

private theorem exp_gt (n : ℕ) : (n+1)^2 < 2^(n+2) := by
  by_cases h : 2≤n
  · induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n+1+2=n+2+1 by omega,pow_succ (2:ℕ) (n+2)]
      nlinarith
  interval_cases n <;> decide

variable {y : Fin (n+1) → ℕ}

theorem Span.sorted_diameter (h : Span M y) (hy : StrictMono y) : M<2*(n+1+1) := by
  by_contra! big
  have cap (i) := mem_Icc.mp (h.mem i)
  have lo : StrictMono (fun i => y i-1) := by
    intro i j ij
    dsimp only
    have := cap i
    have := hy ij
    omega
  have hi : StrictMono (fun i : Fin (n+1) => M-y i.rev) := by
    intro i j ij
    dsimp only
    have := cap i.rev
    have e := hy (Fin.rev_lt_rev.mpr ij)
    omega
  have lower (i : Fin n) :
      2*((i.val+1)*(i.rev.val+1)) ≤ y i.castSucc * reflect M (y i.castSucc) := by
    have l := sorted_bound lo i.castSucc
    have u := sorted_bound hi i.castSucc.rev
    have c := cap i.castSucc
    rw [Fin.rev_rev,Fin.val_rev,Fin.val_castSucc] at u
    rw [Fin.val_castSucc] at l
    rw [reflect,ite_eq_right (by omega),Fin.val_rev]
    apply distance_le <;> omega
  have prod := Finset.prod_le_prod (s:=univ) (fun i _ => lower i)
  have rev : (∏ i : Fin n, (i.rev.val+1))=∏ i : Fin n, (i.val+1) :=
    Equiv.prod_comp Fin.revPerm (fun i => i.val+1)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    rev,index_prod,← sq] at prod
  have both := Nat.mul_le_mul h.left h.right
  rw [← prod_mul_distrib,Fin.prod_univ_castSucc,h.top hy,reflect,ite_eq_left rfl,
    ← sq,← sq,Nat.factorial_succ,Nat.factorial_succ] at both
  have p : 0<(n+1+1)^2*n.factorial^2 :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (Nat.factorial_pos _) _)
  apply (not_lt_of_ge both)
  calc
    _ = (n+1)^2*((n+1+1)^2*n.factorial^2) := by ring
    _ < 2^(n+2)*((n+1+1)^2*n.factorial^2) := Nat.mul_lt_mul_of_pos_right (exp_gt n) p
    _ = (2^n*n.factorial^2)*(2*(n+1+1))^2 := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul prod (Nat.pow_le_pow_left big _)

theorem Span.diameter {v : Fin n → ℕ} (h : Span M v) : M<2*(n+1) := by
  cases n with
  | zero => obtain ⟨i,_⟩ := h.last; exact Fin.elim0 i
  | succ r =>
    exact (h.permute (Tuple.sort v)).sorted_diameter
      ((Tuple.monotone_sort v).strictMono_of_injective (h.inj.comp (Tuple.sort v).injective))

end WordBases.Pieces.WindowPoly.Spare
