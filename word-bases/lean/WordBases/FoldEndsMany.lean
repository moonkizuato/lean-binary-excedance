module
public import WordBases.FoldEndsControl

/-! Four or more positive digits are strictly suboptimal up to the first transition. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem Control.skip (c : Control z n (i+1) v) : Control z n i (0::v) := by
  have g (D : Finset State) : volume z i (0::v) D=volume z (i+1) v D := by
    simp only [volume,flow_zero]
  constructor
  · intro s
    rw [g,occupied,ite_eq_left rfl,zero_add]
    exact c.full s
  · intro j e s
    rw [g,occupied,ite_eq_left rfl,zero_add]
    exact c.part j (by omega) s
  intro a b
  rw [flow_zero,occupied,ite_eq_left rfl,zero_add]
  exact c.single a b

theorem control (hz : 0 < z) (low : z ≤ 1/512) (h : Window z n)
    (e : i+v.length=n) : Control z n i v := by
  induction v generalizing i with
  | nil =>
    constructor
    · exact fun _ => empty_volume z i _
    · exact fun _ _ _ => empty_volume z i _
    intro a b
    rw [flow_nil,occupied,point]
    split <;> norm_num
  | cons w v ih =>
    rw [List.length_cons] at e
    have c := ih (show i+1+v.length=n by omega)
    rcases Nat.eq_zero_or_pos w with rfl|p
    · exact c.skip
    exact c.advance hz low h (by omega) p

theorem many (hz : 0 < z) (low : z ≤ 1/512) (h : Window z n)
    (g : v.length=n) (e : 4 ≤ occupied v) : mass z v < z^2*side z n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' e
  obtain ⟨i,w,u,hw,f,rfl⟩ := extract (show occupied v=k+3+1 by omega)
  simp only [List.length_append,List.length_replicate,List.length_cons] at g
  have c := control hz low h (show i+1+u.length=n by omega)
  have d := c.part i (by omega) (0+0+w)
  have p := row_step hz hw (point_nn hz _) c.single 0 0
  rw [f,restricted] at d
  rw [f,point] at p
  rw [mass_flow,zeros,zero_add]
  have a := distance_nonneg z (show i < n by omega)
  have q : distance z n i ≤ ((n:ℝ)-1)*z^2 := by
    rw [distance]
    exact mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)
  have r := cubic_lt a (h.dist i)
  have b : cubic (distance z n i) + 24*z < side z n := by
    unfold side
    linarith only [q,r,low]
  linarith only [p,mul_le_mul_of_nonneg_left d (sq_nonneg z),
    mul_lt_mul_of_pos_left b (pow_pos hz 2)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
