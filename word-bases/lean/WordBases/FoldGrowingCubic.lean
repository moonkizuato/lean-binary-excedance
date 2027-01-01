module
public import WordBases.FoldGrowingLength

/-! The first k support changes all occur when (32 * (k + 2))^3 < n. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def size (k : ℕ) : ℕ := (32*(k+2))^3 + 1

def span (k : ℕ) : ℝ := 3*((k:ℝ)+2)

theorem span_large (hk : 0 < k) : 8 ≤ span k := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold span
  linarith only [a]

theorem length_span (e : size k ≤ n) : 1156*(span k)^3 ≤ (n:ℝ)-1 := by
  have d : (↑(size k):ℝ) ≤ n := by exact_mod_cast e
  unfold size at d
  push_cast at d
  unfold span
  linarith only [d,show 0 ≤ ((k:ℝ)+2)^3 by positivity]

theorem span_bound (hr : 0 < r) (a : r ≤ k) :
    junction r+3/2 ≤ span k ∧ junction (r+1) ≤ span k := by
  have f : (r:ℝ) ≤ k := by exact_mod_cast a
  have b₀ := junction_high (show 0 < r+1 by omega)
  rw [Nat.cast_succ] at b₀
  unfold span
  constructor <;> linarith only [f,b₀,junction_high hr]

theorem size_two (e : size k ≤ n) : 2 ≤ n := by
  have v : 0 < (32*(k+2))^3 := by positivity
  unfold size at e
  omega

theorem size_mono (a : r ≤ k) : size r ≤ size k := by
  unfold size
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _

theorem cubic_switch (hr : 0 < r) (e : size r ≤ n) :
    Switch n r (threshold n r) ∧ Light n (threshold n r) ∧
      |scaled n (threshold n r)-junction r| ≤ 51*((r:ℝ)+2)*threshold n r ∧
      51*((r:ℝ)+2)*threshold n r < 1/2 := by
  obtain ⟨a,b₀⟩ := span_bound hr le_rfl
  have u₀ := single_switch hr (span_large hr) (length_span e) a b₀
  rwa [show 51*((r:ℝ)+2)*threshold n r=17*threshold n r*span r by unfold span; ring]

theorem cubic_segment (e : size k ≤ n) : Segment n k :=
  ⟨size_two e,fun _ hr a => (cubic_switch hr ((size_mono a).trans e)).1⟩

theorem cubic_location (hr : 0 < r) (e : size r ≤ n) :
    |scaled n (threshold n r)-junction r| < 1/2 :=
  (cubic_switch hr e).2.2.1.trans_lt (cubic_switch hr e).2.2.2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
