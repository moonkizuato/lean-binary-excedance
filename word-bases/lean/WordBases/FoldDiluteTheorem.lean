module
public import WordBases.FoldDiluteGap

/-! Quantitative convergence of the unique switch of each fixed rank. The error in the weight itself is bounded by a constant over n minus one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem weight_error (hn : 2 ≤ n) (p : 0 < z) (hx : 0 < x) (h : 0 < C)
    (e : |scaled n z-x| ≤ C*z) :
    |z-sample x n| ≤ C/((n:ℝ)-1) := by
  obtain ⟨a,b⟩ := sample_spec hx hn
  have t : (2:ℝ) ≤ n := by exact_mod_cast hn
  have u : 0 < (n:ℝ)-1 := by linarith
  apply (le_div_iff₀ u).mpr
  apply le_of_mul_le_mul_right _ (add_pos p a)
  calc
    |z-sample x n| * ((n:ℝ)-1)*(z+sample x n) =
        |(z-sample x n)*((n:ℝ)-1)*(z+sample x n)| := by
      rw [abs_mul,abs_mul,abs_of_pos (add_pos p a),abs_of_pos u]
    _ = |scaled n z-x| := by
      congr 1
      conv_rhs => rhs; rw [← b]
      unfold scaled
      ring
    _ ≤ C*z := e
    _ ≤ C*(z+sample x n) := by gcongr; linarith

theorem effective_rate (hr : 0 < r) {B : ℕ} (hB : junction r + 2 < B) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧
      |scaled n (threshold n r)-junction r| ≤ factor r*cost B*threshold n r ∧
      |threshold n r-sample (junction r) n| ≤ factor r*cost B/((n:ℝ)-1) := by
  obtain ⟨N,a,g⟩ := threshold_limit hr zero_lt_one
  have p := junction_pos hr
  have b := ceiling_pos B
  have t : 5 < junction r := by
    rcases eq_or_lt_of_le (by omega : 1 ≤ r) with e|e
    · subst r
      exact small_junction.1
    exact small_junction.1.trans (junction_mono (by decide) e)
  obtain ⟨M,_,f⟩ := sample_small (show 0 < junction r+1 by linarith)
    (show 0 < min 1 (1/(4*ceiling B)) by positivity)
  refine ⟨max N M,by omega,fun n e => ?_⟩
  obtain ⟨i,j⟩ := max_le_iff.mp e
  have hn := a.trans i
  obtain ⟨s,l⟩ := g n i
  change |scaled n (threshold n r)-junction r| < 1 at l
  obtain ⟨v,w⟩ := abs_lt.mp l
  have lt : threshold n r < sample (junction r+1) n := by
    have h := sample_increasing (x:=scaled n (threshold n r))
      (by linarith) (show scaled n (threshold n r)<junction r+1 by linarith) hn
    obtain ⟨y,q⟩ := sample_spec (show 0 < scaled n (threshold n r) by linarith) hn
    rcases lt_trichotomy (threshold n r) (sample (scaled n (threshold n r)) n) with d|d|d
    · exact d.trans h
    · exact d.trans_lt h
    exact (q.not_lt (scaled_mono hn y d)).elim
  obtain ⟨x,y⟩ := lt_min_iff.mp (lt.trans (f n j))
  have h := near_regime hB s.pos p.le x l y
  have u := s.bound h hn hr (by linarith)
  exact ⟨s,u,weight_error hn s.pos p (mul_pos (factor_pos r) (cost_pos B)) u⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
