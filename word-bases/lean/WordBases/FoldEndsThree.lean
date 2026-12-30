module
public import WordBases.FoldEndsCentral

/-! Recognizing every vector with exactly three occupied sites, including runs of zeros. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem count_zero (e : occupied v=0) : v=List.replicate v.length 0 := by
  exact zero_tail (Nat.eq_zero_of_not_pos (fun w => (count_pos w).ne' e))

theorem extract (e : occupied v=k+1) :
    ∃ i a u, 0 < a ∧ occupied u=k ∧ v=List.replicate i 0 ++ a::u := by
  have p : 0 < v.sum := by
    by_contra! h
    rw [zero_tail (by omega : v.sum=0)] at e
    have r := count_skip v.length []
    rw [List.append_nil,occupied] at r
    omega
  obtain ⟨i,a,u,ha,rfl⟩ := tail_pos v p
  rw [count_skip,occupied,ite_eq_right ha.ne'] at e
  exact ⟨i,a,u,ha,by omega,rfl⟩

theorem three_shape (e : occupied v=3) :
    ∃ l a u w h b k, 0 < a ∧ 0 < w ∧ 0 < b ∧ v=shape l a u w h b k := by
  obtain ⟨l,a,s,ha,f,rfl⟩ := extract e
  obtain ⟨u,w,t,hw,g,rfl⟩ := extract f
  obtain ⟨h,b,r,hb,c,rfl⟩ := extract g
  refine ⟨l,a,u,w,h,b,r.length,ha,hw,hb,?_⟩
  unfold shape
  conv_lhs => rw [count_zero c]

theorem challenger_count (hi : 0 < i) (hj : 0 < j) :
    occupied (challenger i j)=3 := by
  simp only [challenger,shape,count_skip,occupied,ite_eq_right hi.ne',ite_eq_right hj.ne']
  simp [occupied]

theorem ends_count (hn : 2 ≤ n) : occupied (ends n)=2 := by
  have h : n ≠ 0 := by omega
  simp only [ends,pair,count_skip,occupied,ite_eq_right h]
  rfl

def Winners (z : ℝ) (n : ℕ) (v : List ℕ) : Prop :=
  (v=ends n ∧ splitValue z n ≤ side z n) ∨
  ((v=challenger (lower n) (higher n) ∨ v=challenger (higher n) (lower n)) ∧
    side z n ≤ splitValue z n)

theorem best_pos (hz : 0 < z) (hn : 3 ≤ n) : 0 < z^2*best z n :=
  mul_pos (pow_pos hz _) (lt_of_lt_of_le (side_pos z (by omega)) (le_max_left ..))

theorem Winners.mass (h : Winners z n v) (hn : 3 ≤ n) :
    Spacing.mass z v=z^2*best z n := by
  obtain ⟨p,q,_⟩ := halves hn
  rcases h with ⟨rfl,e⟩ | ⟨k,e⟩
  · rw [ends_mass z (by omega),best,max_eq_left e]
  rw [best,max_eq_right e,splitValue]
  rcases k with rfl|rfl
  · rw [challenger_mass z p q,mul_assoc]
  rw [challenger_mass z q p,mul_assoc,mul_comm (rate z (higher n))]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
