module
public import WordBases.FoldShiftedSharp

/-! Explicit decisions at the first tie, and simultaneous advance and support selection at any prescribed finite set of limiting ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem first_sample (h : 1441793 ≤ n) (g : ls.length=n) :
    mass (sample (junction 1) n) ls=peak (sample (junction 1) n) n ↔
      ls=challenger (SparseEnds.lower n) (higher n) ∨
      ls=challenger (higher n) (SparseEnds.lower n) := by
  have hn : 2 ≤ n := by omega
  have hn₃ : 3 ≤ n := by omega
  have p : 1429155 ≤ n := by omega
  obtain ⟨v,e⟩ := sample_spec (junction_pos (by decide : 0 < 1)) hn
  have j : junction 1 < 11/2 := by
    rw [junction_one]
    obtain ⟨_,u⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3)
    nlinarith
  have w : SparseEnds.Window (sample (junction 1) n) n := (e.trans_lt j).le
  have l : sample (junction 1) n ≤ 1/512 := by
    apply le_of_lt
    apply scale_lt hn (by norm_num)
    rw [e,scaled]
    have t : (1441793:ℝ) ≤ n := by exact_mod_cast h
    linarith only [j,t]
  have u := (first_bracket p).2.2.1
  rw [first_threshold p] at u
  obtain ⟨a,_,b⟩ := SparseEnds.crossing_spec p
  have t := higher_weight a u hn₃ b.ge
  rw [(window_maximum v l w hn₃).2 _ g,Winners]
  simp only [t.not_ge,t.le,and_false,false_or,and_true]

theorem simultaneous (k : ℕ) (hu : 0 < u) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ r : ℕ, 0 < r → r ≤ k →
      Switch n r (threshold n r) ∧ threshold n r < sample (junction r) n ∧
      |travel n r-advance r| < u ∧ Only n (sample (junction r) n) (r+1) := by
  induction k with
  | zero => exact ⟨3,le_rfl,fun _ _ _ h t => (h.not_ge t).elim⟩
  | succ k ih =>
    have p : 0 < k+1 := by omega
    obtain ⟨M,m,f⟩ := ih
    obtain ⟨L,_,g⟩ := advance_limit p hu
    obtain ⟨J,_,a⟩ := advanced p
    obtain ⟨I,_,b⟩ := at_junction p
    refine ⟨max (max M L) (max J I),by omega,fun n t r hr e => ?_⟩
    rcases Nat.le_succ_iff.mp e with q|q
    · exact f n (by omega) r hr q
    subst r
    obtain ⟨s,v⟩ := a n (by omega)
    exact ⟨s,v,(g n (by omega)).2,b n (by omega)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
