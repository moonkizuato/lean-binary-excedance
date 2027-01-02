module
public import WordBases.FoldMixtureMinimum

/-! Modify the minimizing path by a summable amount to avoid half ties at all lengths. The bound is simultaneous over all stopping lengths. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def inside (u : ℝ) (n : ℕ) :=
  max (targetShift n-1/2+u/(n:ℝ)-u/((n:ℝ)+1))
    (min (targetShift n+1/2-(u/(n:ℝ)-u/((n:ℝ)+1))) (follow n))

theorem margin (h : 675000001 ≤ n) (p : 0 < u) (q : u ≤ 1) :
    0 < u/(n:ℝ)-u/((n:ℝ)+1) ∧ u/(n:ℝ)-u/((n:ℝ)+1) ≤ 1/2 := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have e : (0:ℝ) < n := by linarith only [a]
  have b : u/(n:ℝ) ≤ 1/2 := (div_le_iff₀ e).mpr (by linarith only [a,q])
  exact ⟨sub_pos.mpr (div_lt_div_of_pos_left p e (by linarith)),
    (sub_le_self _ (by positivity)).trans b⟩

theorem inside_strict (h : 675000001 ≤ n) (p : 0 < u) (q : u ≤ 1) :
    |inside u n-targetShift n| < 1/2 := by
  obtain ⟨l,r⟩ := margin h p q
  rw [abs_lt,inside]
  constructor
  · rw [lt_sub_iff_add_lt,lt_max_iff]
    left
    linarith only [l]
  rw [sub_lt_iff_lt_add,max_lt_iff]
  constructor
  · linarith only [r]
  exact lt_of_le_of_lt (min_le_left ..) (by linarith only [l])

theorem inside_close (h : 675000001 ≤ n) (p : 0 < u) (q : u ≤ 1) :
    |inside u n-follow n| ≤ u/(n:ℝ)-u/((n:ℝ)+1) := by
  have t := abs_le.mp (follow_tracks _ n h le_rfl)
  have l := (margin h p q).1
  rw [abs_le,inside]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_trans (le_min (by linarith only [t]) (by linarith only [l])) (le_max_right ..)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [t]) ((min_le_right ..).trans (by linarith only [l]))

theorem strict_hits (h : 675000001 ≤ n) (q : |dft n-targetShift n| < 1/2)
    (p : Near dft pred) : pred n=count3 n := by
  apply hit_sufficient p h
  rw [abs_lt,trend_error]
  rw [targetShift,abs_lt] at q
  constructor <;> linarith only [q]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
