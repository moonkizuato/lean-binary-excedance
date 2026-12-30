module
public import WordBases.FoldDiluteUpper
public import WordBases.FoldSpacePieces

/-! A flexible first gap and equally spaced subsequent marks. Both boundary orientations contribute at the first site. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {m : ℕ}

open SparseEnds Moment

def pattern (d k m : ℕ) :=
  d :: gap d ((d+k+1) :: gap k (inside k m))

theorem pattern_length (hd : 0 < d) (hk : 0 < k) (m : ℕ) :
    (pattern d k m).length = d+k*(m+1)+1 := by
  rw [pattern,List.length_cons,gap_size hd,List.length_cons,gap_size hk,inside_size hk,Nat.mul_succ]
  omega

theorem gap_count (k : ℕ) (ls : List ℕ) : occupied (gap k ls) = occupied ls := by
  unfold gap
  induction k-1 with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,occupied,ite_eq_left rfl,zero_add,ih]

theorem inside_count (hk : 0 < k) (m : ℕ) : occupied (inside k m) = m+1 := by
  induction m with
  | zero => simp [inside,occupied]
  | succ m ih =>
    rw [inside,occupied,ite_eq_right (by omega),gap_count,ih]
    omega

theorem pattern_count (hd : 0 < d) (hk : 0 < k) (m : ℕ) :
    occupied (pattern d k m) = m+2+1 := by
  rw [pattern,occupied,ite_eq_right hd.ne',gap_count,occupied,
    ite_eq_right (by omega),gap_count,inside_count hk]
  omega

theorem block_power (z : ℝ) (k m : ℕ) :
    ((k:ℝ)*z^2)^m ≤ blocks z k m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [blocks,pow_zero]
  | one => rw [blocks,pow_one]
  | more m f g =>
    rw [blocks,pow_succ']
    have v : 0 ≤ blocks z k m := (by positivity : 0 ≤ ((k:ℝ)*z^2)^m).trans f
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

theorem next_lower (hz : 0 < z) (hk : 0 < k) (m : ℕ)
    {p : State} (hp : p ∈ antidiagonal d) :
    z^2*((k:ℝ)*z^2)^(m+1) ≤
      flow z d p.1 p.2 ((d+k+1) :: gap k (inside k m)) := by
  have e := mem_antidiagonal.mp hp
  refine le_trans ?_ (start_lower hz.le hk (by omega : p.1 ≤ d) (by omega : p.2 ≤ d)
    (by omega : d+k+1=(d-p.1)+(d-p.2)+k+1) (inside_lower hz.le hk m))
  rw [pow_succ' _ m]
  have h := mul_le_mul_of_nonneg_left (block_power z k m)
    (by positivity : 0 ≤ (k:ℝ)*z^2*z^2)
  linarith only [h]

theorem pattern_lower (hz : 0 < z) (hd : 0 < d) (hk : 0 < k) (m : ℕ) :
    z^2 * (rate z d * ((k:ℝ)*z^2)^(m+1)) ≤ mass z (pattern d k m) := by
  rw [pattern,mass_flow,flow_transfer _ _ _ _ _ hd,Nat.zero_add,Nat.zero_add]
  rw [← border_sum z hd,mul_left_comm, sum_mul]
  refine sum_le_sum (fun p hp => ?_)
  rw [skip _ _ _ _ _ hd,zero_add]
  exact mul_le_mul_of_nonneg_left (next_lower hz hk m hp) (border_nn hz 0 p)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
