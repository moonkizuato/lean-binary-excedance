module
public import WordBases.FoldOrbitSpacing

/-! Any fixed nontrivial interval in the four-site part of the window gives a square-root law for the number of changes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

structure Arc (u v : ℝ) : Prop where
  left : 27/4 ≤ u
  order : u < v
  right : v ≤ 6751/1000

def start : ℕ := 675100001

def lengthScale (n : ℕ) := root 2 ((n:ℝ)-1)

def density (u v : ℝ) := span (root 2 u) (root 2 v)

def tally (u v : ℝ) (n : ℕ) := (changes n (sample u n) (sample v n)).ncard

theorem Arc.pos (h : Arc u v) : 0 < u := by linarith only [h.left]

theorem Arc.density_pos (h : Arc u v) : 0 < density u v := by
  obtain ⟨a,b⟩ := root_spec (by decide : 0 < 2) h.pos
  obtain ⟨c,d⟩ := root_spec (by decide : 0 < 2) (h.pos.trans h.order)
  have k : root 2 u < root 2 v := by nlinarith only [a,b,c,d,h.order]
  exact mul_pos (by norm_num : (0:ℝ) < 2/3) (sub_pos.mpr (one_div_lt_one_div_of_lt a k))

theorem scale_spec (g : 2 ≤ n) :
    0 < lengthScale n ∧ lengthScale n^2=(n:ℝ)-1 := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast g
  exact root_spec (by decide) (by linarith)

theorem reciprocal_sample (g : 2 ≤ n) (p : 0 < u) :
    1/sample u n=lengthScale n*(1/root 2 u) := by
  obtain ⟨a,b⟩ := root_spec (by decide : 0 < 2) p
  obtain ⟨c,d⟩ := scale_spec g
  obtain ⟨t,j⟩ := sample_spec p g
  have k : lengthScale n*sample u n=root 2 u := by
    have r : (lengthScale n*sample u n)^2=(root 2 u)^2 := by rw [mul_pow,d,b];exact j
    exact (pow_left_inj₀ (mul_pos c t).le a.le (by decide : 2 ≠ 0)).mp r
  field_simp
  linarith only [k]

theorem scaled_span (h : Arc u v) (g : 2 ≤ n) :
    span (sample u n) (sample v n)=lengthScale n*density u v := by
  unfold density span
  rw [reciprocal_sample g h.pos,reciprocal_sample g (h.pos.trans h.order)]
  ring

theorem throughout (g : start ≤ n) (hz : 0 < z)
    (l : 27/4 ≤ scaled n z) (r : scaled n z ≤ 6751/1000) :
    Zone n z ∧ Only n z 3 := by
  have a : (675100001:ℝ) ≤ n := by exact_mod_cast g
  have h : Zone n z := by
    refine ⟨hz,?_,by linarith only [l],r⟩
    by_contra! k
    have p := pow_lt_pow_left₀ k (by norm_num) (by decide : 2 ≠ 0)
    rw [scaled] at r
    linarith only [r,mul_le_mul_of_nonneg_right a (sq_nonneg z),p]
  exact ⟨h,h.upper_only (by rw [junction_two];exact l)⟩

theorem Arc.weights (h : Arc u v) (g : start ≤ n) :
    Zone n (sample u n) ∧ Zone n (sample v n) ∧
    Wins n (sample u n) 3 ∧ sample u n < sample v n := by
  have d : 2 ≤ n := by unfold start at g;omega
  obtain ⟨l,a⟩ := sample_spec h.pos d
  obtain ⟨r,b⟩ := sample_spec (h.pos.trans h.order) d
  have k := throughout g l (h.left.trans_eq a.symm) (a.le.trans (h.order.le.trans h.right))
  have j := throughout g r ((h.left.trans h.order.le).trans_eq b.symm) (b.le.trans h.right)
  exact ⟨k.1,j.1,k.2.wins l,sample_increasing h.pos h.order d⟩

theorem square_root_law (h : Arc u v) (g : start ≤ n) :
    lengthScale n*density u v-10001/10000 < (tally u v n:ℝ) ∧
    (tally u v n:ℝ) < lengthScale n*density u v+1 := by
  obtain ⟨p,q,a,b⟩ := h.weights g
  rw [← scaled_span h (show 2 ≤ n by unfold start at g;omega)]
  exact count_error p q a b

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
