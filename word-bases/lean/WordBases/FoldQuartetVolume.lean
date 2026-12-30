module
public import WordBases.FoldQuartetCap

/-! A uniform estimate for every suffix. The bound on a full antidiagonal is fourteen, independently of the number of marks. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def bound (z x : ℝ) (k : ℕ) := term x k+70*z*cap x

theorem Band.max (h : Band n z) (hx : 0 ≤ x) (e : x ≤ 7) (k : ℕ) :
    bound z x k ≤ 14 := by
  unfold bound
  linarith only [term_small hx e k,h.low,mul_le_mul_of_nonneg_left (cap_bounds hx e).2 h.pos.le]

theorem Band.step (h : Band n z) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x ≤ 7) (k : ℕ) :
    y*bound z x k + 2*z*14 ≤ bound z (x+y) (k+1) := by
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left (cap_step hx hy e) h.pos.le,product_step hx hy k]

theorem Band.point (h : Band n z) (k : ℕ) :
    z^2*14+2*z*Dilute.single 2 z k ≤ Dilute.single 2 z (k+1) := by
  match k with
  | 0 =>
    norm_num [Dilute.single]
    linarith only [mul_le_mul_of_nonneg_right h.low h.pos.le,h.pos]
  | 1 =>
    norm_num [Dilute.single,ceiling]
    linarith only [sq_nonneg z]
  | k+2 =>
    norm_num [Dilute.single,ceiling]
    linarith only [mul_le_mul_of_nonneg_right h.low (sq_nonneg z),sq_nonneg z]

structure Budget (n : ℕ) (z : ℝ) (i : ℕ) (ls : List ℕ) : Prop where
  full : ∀ s, SparseEnds.volume z i ls (antidiagonal s) ≤ 14
  cut : ∀ j, j < i → ∀ s, SparseEnds.volume z i ls (SparseEnds.cut s j) ≤
    bound z (SparseEnds.distance z n j) (occupied ls)
  row : ∀ a b, flow z i a b ls ≤ Dilute.single 2 z (occupied ls)

theorem Budget.first (h : Band n z) : Budget n z n [] := by
  constructor
  · exact fun _ => (empty_volume ..).trans (by norm_num)
  · intro j e s
    rw [occupied,bound,term_zero]
    have p := (cap_bounds (distance_nonneg z e) (h.le j)).1
    exact (empty_volume ..).trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num) h.pos.le) (zero_le_one.trans p)))
  intro a b
  rw [flow_nil,occupied,Dilute.single]
  split <;> norm_num

theorem Budget.step (h : Band n z) (c : Budget n z (i+1) ls) (g : i < n) (hw : 0 < w) :
    Budget n z i (w::ls) := by
  have hx := distance_nonneg z g
  have hz := h.pos
  have p := h.le i
  have u := c.cut i (by omega)
  have f (D : Finset State) (s k : ℕ) (sub : D ⊆ antidiagonal s)
      (count : #{p ∈ D | ready i p} ≤ k) :
      SparseEnds.volume z i (w::ls) D ≤
        bound z (SparseEnds.distance z n i+(k:ℝ)*z^2) (occupied ls+1) := by
    refine (volume_step hz hw sub count ls).trans (le_trans ?_
      (h.step hx (by positivity) p _))
    exact add_le_add (mul_le_mul_of_nonneg_left (u _) (by positivity))
      (mul_le_mul_of_nonneg_left (c.full _) (by positivity))
  constructor
  · intro s
    have r := f _ s _ (by rfl) (whole_count s i)
    rw [full_distance] at r
    exact r.trans (h.max (by positivity) h.size _)
  · intro j e s
    rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1,shift_distance z n e]
    exact f _ s _ (filter_subset ..) (cut_count s i j)
  intro a b
  rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1]
  refine (row_step hz hw (Dilute.single_nn 2 hz _) c.row a b).trans
    (le_trans (add_le_add ?_ le_rfl) (h.point _))
  exact mul_le_mul_of_nonneg_left ((u _).trans (h.max hx p _)) (sq_nonneg z)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
