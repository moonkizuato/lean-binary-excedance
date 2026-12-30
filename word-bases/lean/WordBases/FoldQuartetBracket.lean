module
public import WordBases.FoldQuartetPersist

/-! The lower endpoint selects the triple. Already at the old limiting junction only four-site vectors win. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem Zone.lower_only (h : Zone n z) (f : scaled n z=6749/1000) :
    Only n z 2 := by
  have p : 1/5000 ≤ 9/4-mid n z := by
    rw [mid,f]
    linarith only [h.low,sq_nonneg z]
  have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.high.le 2
  have w := mul_le_mul u p (by norm_num) (sq_nonneg _)
  have t : target n z+z^4/2 ≤ mid n z^3 + 11*z^2 := by
    rw [target]
    linarith only [mul_le_mul_of_nonneg_right h.square (sq_nonneg z),
      mul_le_mul_of_nonneg_right h.bounded.le (sq_nonneg z),pow_pos h.pos 3,sq_nonneg z]
  have hn : 3 ≤ n := by have := h.len;omega
  have c := (centered z hn).1
  have v : 9/4*mid n z^2-z^4/4 ≤ splitValue z n := by
    unfold mid
    linarith only [c]
  intro ls len win
  rcases ranks h len win with g|g
  · exact g
  have r := (sharp_peak h ⟨ls,len,win,g⟩).2
  linarith only [r,t,w,v,triple_lower h.pos hn,h.square,
    mul_le_mul_of_nonneg_right h.square (sq_nonneg z)]

theorem Zone.upper_only (h : Zone n z) (f : junction 2 ≤ scaled n z) :
    Only n z 3 := by
  intro ls len win
  rcases ranks h len win with g|g
  · linarith only [earlier h ⟨ls,len,win,g⟩,f,h.pos,sq_nonneg z]
  exact g

def startN : ℕ := 675000001
def leftX : ℝ := 6749/1000

theorem long (h : startN ≤ n) : 1429155 ≤ n := by
  unfold startN at h
  omega

theorem in_zone (h : startN ≤ n) (hz : 0 < z) (p : leftX ≤ scaled n z)
    (q : scaled n z ≤ junction 2) : Zone n z := by
  rw [junction_two] at q
  have a : (675000001:ℝ) ≤ n := by exact_mod_cast h
  refine ⟨hz,?_,p,by linarith only [q]⟩
  by_contra! b
  have r := pow_lt_pow_left₀ b (by norm_num) (by decide : 2 ≠ 0)
  rw [scaled] at q
  linarith only [q,mul_le_mul_of_nonneg_right a (sq_nonneg z),r]

theorem bracket (h : startN ≤ n) :
    Only n (sample leftX n) 2 ∧ Only n (sample (junction 2) n) 3 := by
  have a := long h
  have hn : 2 ≤ n := by omega
  obtain ⟨p,x⟩ := sample_spec (by norm_num [leftX] : 0 < leftX) hn
  obtain ⟨q,y⟩ := sample_spec (junction_pos (by decide : 0 < 2)) hn
  have r : leftX < junction 2 := by norm_num [leftX,junction_two]
  exact ⟨(in_zone h p x.ge (x.trans_le r.le)).lower_only x,
    (in_zone h q (r.le.trans_eq y.symm) y.le).upper_only y.ge⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
