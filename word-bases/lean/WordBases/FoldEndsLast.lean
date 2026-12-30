module
public import WordBases.FoldEndsEdges

/-! The last positive digit is a single column, even with a trailing run of zeros. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem last (z : ℝ) (hw : 0 < w) (e : a+b+w=n+n) (g : i+1+k=n) :
    flow z i a b (w::List.replicate k 0) = move z i (a,b) (n,n) := by
  rw [flow_transfer z _ _ _ _ hw,sum_eq_single_of_mem (n,n) (mem_antidiagonal.mpr e.symm)]
  · rw [← List.append_nil (List.replicate k 0),zeros,g,flow_nil]
    simp
  intro q _ ne
  rw [← List.append_nil (List.replicate k 0),zeros,g,flow_nil,ite_eq_right (by
    rintro ⟨u,v⟩
    exact ne (Prod.ext u v)),mul_zero]

theorem last_square (hz : 0 < z) (hw : 0 < w) (e : s+w=n+n) (g : i+1+k=n) :
    energy z i s (w::List.replicate k 0) ≤ z^2*side z w := by
  refine le_of_eq_of_le ?_ (col_square hz hw e (show i < n by omega))
  rw [energy]
  refine sum_congr rfl (fun p hp => ?_)
  rw [last z hw (by rw [mem_antidiagonal.mp hp,e]) g]

theorem zero_tail (e : v.sum=0) : v=List.replicate v.length 0 := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    rw [List.sum_cons] at e
    rw [List.length_cons,List.replicate_succ,show w=0 by omega]
    exact congrArg (List.cons 0) (ih (by omega))

theorem tail_pos (v : List ℕ) (e : 0 < v.sum) :
    ∃ k w t, 0 < w ∧ v=List.replicate k 0 ++ w::t := by
  induction v with
  | nil => simp at e
  | cons w v ih =>
    by_cases h : w=0
    · subst w
      obtain ⟨k,x,t,hx,rfl⟩ := ih (by simpa using e)
      exact ⟨k+1,x,t,hx,by rw [List.replicate_succ,List.cons_append]⟩
    exact ⟨0,w,v,by omega,rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
