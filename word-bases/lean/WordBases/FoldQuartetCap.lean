module
public import WordBases.FoldQuartetScale

/-! A smaller polynomial majorant on scaled lengths up to seven. Its fixed slack absorbs the single-row term at each step. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

structure Band (n : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  low : z ≤ 1/10^4
  size : (n:ℝ)*z^2 ≤ 7

theorem Zone.band (h : Zone n z) : Band n z := ⟨h.pos,h.low,h.size⟩

theorem Band.down (h : Band n z) (hy : 0 < y) (g : y ≤ z) : Band n y :=
  ⟨hy,g.trans h.low,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le g 2)
    (Nat.cast_nonneg n)).trans h.size⟩

theorem Band.le (h : Band n z) (i : ℕ) : SparseEnds.distance z n i ≤ 7 := by
  have p : ((n:ℝ)-1-i) ≤ n := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact (mul_le_mul_of_nonneg_right p (sq_nonneg _)).trans h.size

def cap (x : ℝ) := (1+x/7)^7

theorem cap_bounds (hx : 0 ≤ x) (e : x ≤ 7) : 1 ≤ cap x ∧ cap x ≤ 128 :=
  ⟨one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+x/7),
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+x/7 ≤ 2) 7).trans (by norm_num)⟩

theorem seventh (hx : 0 ≤ x) : 1+7*x+21*x^2 ≤ (1+x)^7 := by
  linarith only [pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,
    pow_nonneg hx 6,pow_nonneg hx 7]

theorem cap_step (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x ≤ 7) :
    y*cap x+2/5 ≤ cap (x+y) := by
  have u : y+2/5 ≤ (1+y/14)^7 := by
    refine le_trans ?_ (seventh (by positivity))
    linarith only [sq_nonneg (3*y-7)]
  have g : (1+y/14)*(1+x/7) ≤ 1+(x+y)/7 := by
    linarith only [mul_le_mul_of_nonneg_left e hy]
  have t := (cap_bounds hx e).1
  calc
    _ ≤ (y+2/5)*cap x := by linarith only [t]
    _ ≤ (1+y/14)^7 * cap x := mul_le_mul_of_nonneg_right u (by linarith only [t])
    _ ≤ _ := by rw [cap,cap,← mul_pow]; exact pow_le_pow_left₀ (by positivity) g _

theorem term_small (hx : 0 ≤ x) (e : x ≤ 7) (k : ℕ) : term x k ≤ 13 := by
  refine (term_le hx e k).trans ?_
  by_cases p : 4 ≤ k
  · rw [← later _ (by omega : 2 ≤ k)]
    exact (remote (by norm_num) le_rfl p).trans (by norm_num [branch,term])
  interval_cases k <;> norm_num [term]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
