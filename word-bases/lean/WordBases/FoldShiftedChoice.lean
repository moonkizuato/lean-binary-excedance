module
public import WordBases.FoldShiftedProbes

/-! A uniform decision in a bounded window. Every fixed displacement away from the critical translation eventually selects one support size. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def travel (n r : ℕ) := ((n:ℝ)-1)*(sample (junction r) n-threshold n r)

theorem LocalPair.choose (hn : 2 ≤ n) (s : Switch n r (threshold n r))
    (h : LocalPair n r (probe n r x)) :
    (travel n r < x → Only n (probe n r x) r) ∧
    (x < travel n r → Only n (probe n r x) (r+1)) := by
  have v := length_pos hn
  have e := probe_eq hn r x
  unfold travel
  constructor
  · intro t ls g f
    have l : probe n r x < threshold n r := by
      apply lt_of_mul_lt_mul_left _ v.le
      linarith only [e,t]
    have := s.before _ h.1 l ls g f
    have := h.2 ls g f
    omega
  intro t ls g f
  have u : threshold n r < probe n r x := by
    apply lt_of_mul_lt_mul_left _ v.le
    linarith only [e,t]
  have := s.after _ u ls g f
  have := h.2 ls g f
  omega

theorem decision (hr : 0 < r) (hC : 0 < C) (hu : 0 < u) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ x : ℝ, |x| ≤ C →
      0 < probe n r x ∧
      (advance r+u ≤ x → Only n (probe n r x) r) ∧
      (x ≤ advance r-u → Only n (probe n r x) (r+1)) := by
  obtain ⟨M,a,f⟩ := advance_limit hr hu
  obtain ⟨N,_,g⟩ := probe_pair hr hC
  refine ⟨max M N,by omega,fun n t x h => ?_⟩
  obtain ⟨s,e⟩ := f n (by omega)
  change |travel n r-advance r| < u at e
  obtain ⟨l,w⟩ := abs_lt.mp e
  have p := g n (by omega) x h
  obtain ⟨i,j⟩ := LocalPair.choose (by omega) s p
  exact ⟨p.1,fun b => i (by linarith only [b,w]),fun b => j (by linarith only [b,l])⟩

theorem at_junction (hr : 0 < r) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Only n (sample (junction r) n) (r+1) := by
  obtain ⟨N,a,f⟩ := decision hr zero_lt_one (advance_pos r)
  refine ⟨N,a,fun n t => ?_⟩
  simpa [probe] using (f n t 0 (by norm_num)).2.2 (by simp)

theorem advanced (hr : 0 < r) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧ threshold n r < sample (junction r) n := by
  obtain ⟨N,a,f⟩ := advance_limit hr (advance_pos r)
  refine ⟨N,a,fun n t => ?_⟩
  obtain ⟨s,e⟩ := f n t
  have b : 0 < ((n:ℝ)-1)*(sample (junction r) n-threshold n r) := by
    linarith only [(abs_lt.mp e).1]
  exact ⟨s,sub_pos.mp (pos_of_mul_pos_right b (length_pos (by omega : 2 ≤ n)).le)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
