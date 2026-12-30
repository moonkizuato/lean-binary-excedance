module
public import WordBases.FoldEndsCriterion

/-! A product test for the last length at which the two outer marks still win. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def offset (z : ℝ) := (1-z)^2

theorem product_gap (z : ℝ) (g : i+1+j=n) :
    rate z i*rate z j - side z n =
      ((i:ℝ)*z^2-offset z)*((j:ℝ)*z^2-offset z) - (1+2*offset z) := by
  subst n
  simp only [rate,side,offset,Nat.cast_add,Nat.cast_one]
  ring

theorem product_test (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n) :
    mass z (ends n)=peak z n ↔
      ((lower n:ℝ)*z^2-(1-z)^2)*((higher n:ℝ)*z^2-(1-z)^2) ≤ 1+2*(1-z)^2 := by
  rw [optimal_iff hz low hn,splitValue,← sub_nonpos,product_gap z (halves hn).2.2.1,sub_nonpos]
  rfl

theorem odd_halves (d : ℕ) : lower (2*d+1)=d ∧ higher (2*d+1)=d := by
  unfold lower higher
  omega

theorem odd_tie (hz : 0 < z) (low : z ≤ 1/512) (hd : 0 < d)
    (e : ((d:ℝ)*z^2-offset z)^2 = 1+2*offset z) :
    splitValue z (2*d+1)=side z (2*d+1) ∧
    challenger d d ≠ ends (2*d+1) ∧
    ∀ v : List ℕ, v.length=2*d+1 →
      (mass z v=peak z (2*d+1) ↔ v=ends (2*d+1) ∨ v=challenger d d) := by
  have hn : 3 ≤ 2*d+1 := by omega
  have f : splitValue z (2*d+1)=side z (2*d+1) := by
    rw [splitValue,(odd_halves d).1,(odd_halves d).2,← sub_eq_zero,
      product_gap z (by omega : d+1+d=2*d+1),← sq,e,sub_self]
  have l := inside_window hz (by linarith) hn f.le
  refine ⟨f,?_,fun v hv => ?_⟩
  · intro k
    have p := challenger_count hd hd
    rw [k,ends_count (by omega)] at p
    omega
  rw [(window_maximum hz low l hn).2 v hv,Winners,f,(odd_halves d).1,(odd_halves d).2]
  simp

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
