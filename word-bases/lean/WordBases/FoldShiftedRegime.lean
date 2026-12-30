module
public import WordBases.FoldShiftedSquare

/-! The finite hypotheses can be checked by a single smallness test near any fixed junction. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def cutoff (B : ℕ) : ℝ :=
  min (1/32) (min (1/(ceiling B*Dilute.cost B))
    (min (1/(4*ceiling B)) (min (reserve B/(4*ceiling B))
      ((reserve B/ceiling B*reserve B)/(4*ceiling B)))))

theorem cutoff_pos (B : ℕ) : 0 < cutoff B := by
  have := ceiling_pos B
  have := cost_pos B
  have := reserve_pos B
  unfold cutoff
  positivity

theorem at_cutoff (hB : x+2 < B) (p : 0 < z) (hx : 0 ≤ x)
    (l : z < cutoff B) (e : |scaled n z-x| < 1) :
    Fine B n z ∧ z ≤ 1/32 := by
  obtain ⟨a,b⟩ := lt_min_iff.mp l
  obtain ⟨c,d⟩ := lt_min_iff.mp b
  obtain ⟨f,g⟩ := lt_min_iff.mp d
  obtain ⟨i,j⟩ := lt_min_iff.mp g
  have hc := ceiling_pos B
  have k := near_regime hB p hx (by linarith) e f
  have t : 0 < 4*ceiling B := by positivity
  refine ⟨⟨⟨k,?_⟩,?_,?_⟩,a.le⟩
  · rw [mul_comm _ z]
    exact (lt_div_iff₀ (mul_pos hc (cost_pos B))).mp c
  · linarith only [(lt_div_iff₀ t).mp i]
  linarith only [(lt_div_iff₀ t).mp j]

theorem scale_lt (hn : 2 ≤ n) (p : 0 < y)
    (h : scaled n x < scaled n y) : x < y := by
  by_contra! bad
  rcases lt_or_eq_of_le bad with a|a
  · exact (scaled_mono hn p a).not_ge h.le
  rw [a] at h
  exact h.false

theorem near_switch (hr : 0 < r) (hB : junction r+2 < B) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧ Fine B n (threshold n r) ∧ threshold n r ≤ 1/32 := by
  obtain ⟨N,a,g⟩ := threshold_limit hr zero_lt_one
  have p := junction_pos hr
  have q : 0 < junction r+1 := by linarith
  obtain ⟨M,_,f⟩ := sample_small q (cutoff_pos B)
  refine ⟨max 3 (max N M),by omega,fun n e => ?_⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨s,l⟩ := g n (by omega)
  change |scaled n (threshold n r)-junction r| < 1 at l
  obtain ⟨v,w⟩ := sample_spec q hn
  have t : scaled n (threshold n r) < scaled n (sample (junction r+1) n) := by
    linarith only [w,(abs_lt.mp l).2]
  exact ⟨s,at_cutoff hB s.pos p.le ((scale_lt hn v t).trans (f n (by omega))) l⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
