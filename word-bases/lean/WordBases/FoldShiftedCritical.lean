module
public import WordBases.FoldShiftedUniform

/-! The first corrected test lies strictly below the true transition, even at the nominally critical translation. There is no limiting quantifier in this sign test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem endpoint_sign (s : Switch n 1 z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    probe n 1 (advance 1) < z := by
  have v := advance_pos 1
  have q := junction_pos (by decide : 0 < 1)
  have a : 2 ≤ n := by omega
  have t := length_pos a
  have b := (sample_spec q a).1
  have u := s.pos
  have e := (endpoint_shift s low hn).1
  have p : 0 < scaled n z+slope 1*z-junction 1 := by
    rw [slope,ite_eq_left rfl]
    linarith only [e,sq_nonneg z]
  have g := completed a (by decide : 0 < 1) z
  have y : 0 < offset n 1 z := by
    apply pos_of_mul_pos_left (g.symm ▸ (add_pos (mul_pos t p) (pow_pos v 2))) (by positivity)
  rw [offset_eq a] at y
  exact sub_pos.mp (pos_of_mul_pos_right y t.le)

theorem critical_first (h : 1429155 ≤ n) :
    0 < probe n 1 (advance 1) ∧ probe n 1 (advance 1) < threshold n 1 ∧
      Only n (probe n 1 (advance 1)) 1 := by
  have hn : 2 ≤ n := by omega
  have s := endpoint_switch h
  have l := (SparseEnds.crossing_spec h).2.1
  have v : probe n 1 (advance 1) < threshold n 1 := by
    rw [first_threshold h]
    exact endpoint_sign s (by linarith) (by omega)
  have t : sample (junction 1) n < 1 := by
    apply scale_lt hn zero_lt_one
    rw [(sample_spec (junction_pos (by decide)) hn).2,scaled,one_pow,mul_one]
    have e : (1429155:ℝ) ≤ n := by exact_mod_cast h
    linarith [small_junction.2]
  have m : |advance 1| ≤ 4 := by
    rw [abs_of_pos (advance_pos _),advance]
    linarith only [(slope_bounds 1).2]
  have a := (probe_range hn (by decide : 0 < 1) m
    (by linarith only [t,small_junction.1])).1
  exact ⟨a,v,(first_segment h).between (by decide) (by decide) a (Or.inl rfl) v⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
