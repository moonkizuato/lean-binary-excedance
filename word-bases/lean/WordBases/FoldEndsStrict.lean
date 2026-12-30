module
public import WordBases.FoldEndsPositions

/-! The location of the two equal digits is forced without any restriction on the weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem pair_lt (hz : 0 < z) (g : i+j+k+2=n) (h : 0 < i+k) :
    mass z (pair n i j k) < z^2*side z n := by
  rw [pair_mass z g,side]
  have p : ((n-1-2*max i k : ℕ):ℝ) < (n:ℝ)-1 := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ n)]
    exact Nat.cast_lt.mpr (by omega)
  linarith only [mul_lt_mul_of_pos_right p (pow_pos hz 4)]

theorem pair_exact (hz : 0 < z) (g : i+j+k+2=n)
    (h : mass z (pair n i j k)=z^2*side z n) :
    pair n i j k = ends n := by
  by_cases c : 0 < i+k
  · exact ((pair_lt hz g c).ne h).elim
  rw [ends,show i=0 by omega,show j=n-2 by omega,show k=0 by omega]

theorem one_lt (hz : 0 < z) (hn : 2 ≤ n) :
    z^2 < z^2*side z n := by
  exact lt_mul_of_one_lt_right (pow_pos hz 2)
    (lt_of_lt_of_le (by norm_num) (side_two z (by omega)))

theorem lead (hz : 0 < z) (ha : 0 < a) (hn : 2 ≤ n)
    (h : a+v.sum=2*n)
    (p : side z a * energy z (i+1) a v ≤ z^2*(total z a v.sum)^2)
    (u : side z a * energy z (i+1) a v = z^2*(total z a v.sum)^2 → Single a v) :
    flow z i 0 0 (a::v) ≤ z^2*side z n ∧
    (flow z i 0 0 (a::v) = z^2*side z n → a=n ∧ Single n v) := by
  have f := first_step hz ha i v
  rw [mul_assoc] at f
  have e : z^2*(z^2*(total z a v.sum)^2) = (z^2*side z n)^2 := by
    rw [total_eq z h]
    ring
  have q := mul_le_mul_of_nonneg_left p (sq_nonneg z)
  have he := f.trans (le_of_le_of_eq q e)
  constructor
  · nlinarith only [he,one_lt hz hn,sq_nonneg z]
  intro k
  rw [k,← e] at f
  have sv := u (mul_left_cancel₀ (pow_ne_zero 2 hz.ne') (le_antisymm q f))
  rw [sv.sum] at h
  have : a=n := by omega
  exact ⟨this,this ▸ sv⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
