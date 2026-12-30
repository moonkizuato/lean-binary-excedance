module
public import WordBases.FoldDiluteSample

/-! At every sufficiently large integer length a unique weight switches between two consecutive support counts. Its rescaled square converges to the stated crossing. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem junction_previous (hr : 0 < r) :
    0 < junction (r-1) ∧ junction (r-1) < junction r := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with e|e
  · subst r
    have h : junction (1-1)=1 := by norm_num [junction]
    rw [h]
    exact ⟨zero_lt_one, by linarith only [small_junction.1]⟩
  exact ⟨junction_pos (by omega),junction_mono (by omega) (by omega)⟩

theorem bracketing (hr : 0 < r) (hu : 0 < u) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ Interior x r ∧ Interior y (r+1) ∧
      junction r-u < x ∧ y < junction r+u := by
  obtain ⟨p,h⟩ := junction_previous hr
  obtain ⟨x,m,t⟩ := exists_between
    (max_lt h (show junction r-u < junction r by linarith only [hu]))
  obtain ⟨y,w,q⟩ := exists_between
    (lt_min (junction_lt hr) (show junction r < junction r+u by linarith only [hu]))
  obtain ⟨a,b⟩ := max_lt_iff.mp m
  obtain ⟨c,d⟩ := lt_min_iff.mp q
  exact ⟨x,y,p.trans a,t.trans w,⟨hr,Or.inr a,t⟩,⟨by omega,Or.inr (by simpa using w),c⟩,b,d⟩

theorem passage (hr : 0 < r) (hu : 0 < u) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ z : ℝ,
      Switch n r z ∧ |scaled n z-junction r| < u := by
  obtain ⟨x,y,p,q,l,h,a,b⟩ := bracketing hr hu
  obtain ⟨_,L,g,f⟩ := realization p l
  obtain ⟨_,R,t,j⟩ := realization (p.trans q) h
  refine ⟨max L R,le_trans g (le_max_left ..),fun n e => ?_⟩
  obtain ⟨l',r'⟩ := max_le_iff.mp e
  have hn := g.trans l'
  have low := (f n l').2
  obtain ⟨small,high⟩ := j n r'
  obtain ⟨px,ex⟩ := sample_spec p hn
  obtain ⟨_,ey⟩ := sample_spec (p.trans q) hn
  have eq := sample_increasing p q hn
  obtain ⟨z,m,v,d⟩ := switch_between small hn px eq low high
  have left := scaled_mono hn px m
  have right := scaled_mono hn d.pos v
  exact ⟨z,d,abs_lt.mpr ⟨by linarith only [left,ex,a],by linarith only [right,ey,b]⟩⟩

theorem switch_unique (hr : 0 < r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃! z : ℝ, 0 < z ∧ Wins n z r ∧ Wins n z (r+1) := by
  obtain ⟨N,h,f⟩ := passage hr zero_lt_one
  refine ⟨N,h,fun n g => ?_⟩
  obtain ⟨z,t,_⟩ := f n g
  exact ⟨z,⟨t.pos,t.left,t.right⟩,fun _ c => t.unique c.1 c.2.1 c.2.2⟩

theorem all_counts (hr : 0 < r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ z : ℝ, 0 < z ∧ Only n z r := by
  obtain ⟨x,_,p,_,e,_⟩ := bracketing hr zero_lt_one
  obtain ⟨_,N,h,f⟩ := realization p e
  exact ⟨N,h,fun n g => ⟨_,(f n g).1.pos,(f n g).2⟩⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
