module
public import WordBases.FoldEndsThree

/-! The complete comparison through three occupied sites. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem three_top (hz : 0 < z) (low : z ≤ 1/32) (window : Window z n) (hn : 3 ≤ n)
    (g : v.length=n) (e : occupied v=3) (win : z^2*best z n ≤ mass z v) :
    Winners z n v := by
  have good : v.sum=2*v.length := by
    by_contra bad
    rw [mass_invalid z v bad] at win
    exact (best_pos hz hn).not_ge win
  obtain ⟨l,a,u,w,h,b,k,ha,hw,hb,rfl⟩ := three_shape e
  rw [g] at good
  simp only [shape,List.sum_append,List.sum_replicate,smul_zero,zero_add,List.sum_cons] at good
  simp only [shape,List.length_append,List.length_replicate,List.length_cons] at g
  have gl : l+1+u+1+(h+1+k)=n := by omega
  obtain ⟨le,eq⟩ := balanced hz gl hn
  obtain ⟨s,r⟩ := shape_top hz low window ha hw hb rfl rfl gl (by omega)
    (le_max_left ..) (le.trans (le_max_right ..)) win
  have t : best z n=splitValue z n := le_antisymm (r.ge.trans le) (le_max_right ..)
  refine Or.inr ⟨?_,max_eq_right_iff.mp t⟩
  rw [s]
  rcases eq.mp (r.trans t) with ⟨c,d⟩|⟨c,d⟩
  · exact Or.inl (by rw [c,d])
  exact Or.inr (by rw [c,d])

theorem first_three (hz : 0 < z) (low : z ≤ 1/32) (window : Window z n) (hn : 3 ≤ n)
    (g : v.length=n) (e : occupied v ≤ 3) (win : z^2*best z n ≤ mass z v) :
    Winners z n v := by
  rcases eq_or_lt_of_le e with f|f
  · exact three_top hz low window hn g f win
  have u := upper hz (by omega : 2 ≤ n) g (Or.inr (by omega))
  have p : z^2*side z n ≤ z^2*best z n := mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg z)
  have h := (mul_le_mul_iff_right₀ (pow_pos hz 2)).mp (win.trans u.1)
  exact Or.inl ⟨u.2 (le_antisymm u.1 (p.trans win)),(le_max_right ..).trans h⟩

theorem exists_best (z : ℝ) (hn : 3 ≤ n) :
    ∃ v : List ℕ, v.length=n ∧ occupied v ≤ 3 ∧ Winners z n v := by
  obtain ⟨p,q,g,_⟩ := halves hn
  rcases le_total (side z n) (splitValue z n) with e|e
  · exact ⟨_,(challenger_length p q).trans g,(challenger_count p q).le,Or.inr ⟨Or.inl rfl,e⟩⟩
  have h : 2 ≤ n := by omega
  exact ⟨_,ends_length h,(ends_count h).le.trans (by decide),Or.inl ⟨rfl,e⟩⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
