module
public import WordBases.FoldFrequencyRanks

/-! Quantitative rank tests for both halves of a cell. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def below (x : ℝ) (n : ℕ) : Prop := normalized n ≤ 35+22*x
instance (x : ℝ) (n : ℕ) : Decidable (below x n) := by unfold below;infer_instance

theorem threshold_window (h : startN ≤ n) (e : nominalWidth n+1=d)
    (l : 0 ≤ x) (r : x ≤ 1) :
    (below x n → (delta n:ℝ) ≤ (35+22*x)*d) ∧
    (¬below x n → (35+22*x)*d < (delta n:ℝ)+171) := by
  have p := (radius_spec h).1
  obtain ⟨a,b⟩ := radius_bounds h e
  have t : 0 < 35+22*x := by linarith only [l]
  unfold below normalized
  rw [div_le_iff₀ p]
  constructor
  · intro q
    exact q.trans (mul_le_mul_of_nonneg_left a.le t.le)
  intro q
  have := mul_lt_mul_of_pos_left b t
  linarith only [this,lt_of_not_ge q,r]

theorem rank_test (h : startN ≤ n) (e : nominalWidth n+1=d)
    (l : 0 ≤ x) (r : x ≤ 1) (a : 11 ≤ s) (f : 448+t ≤ s*(B-1))
    (low : 35*d+s*j ≤ delta n+90) (high : delta n ≤ 35*d+s*j+277)
    (p : 22*d ≤ s*w+85) (q : s*w ≤ 22*d+t) (g : j ≤ w) :
    (below x n → (j:ℝ) ≤ x*w+B) ∧
    (¬below x n → ((w+1-j:ℕ):ℝ) ≤ (1-x)*w+B) := by
  obtain ⟨u,v⟩ := threshold_window h e l r
  have sa : (11:ℝ) ≤ s := by exact_mod_cast a
  have sp : (0:ℝ) < s := by linarith only [sa]
  have sb : (448:ℝ)+t ≤ (s:ℝ)*B-s := by
    have m : 448+t+s ≤ s*B := by rw [Nat.mul_sub,Nat.mul_one] at f;omega
    have t' : (448:ℝ)+t+s ≤ (s:ℝ)*B := by exact_mod_cast m
    linarith only [t']
  have b₁ : (35:ℝ)*d+(s:ℝ)*j ≤ (delta n:ℝ)+90 := by exact_mod_cast low
  have b₂ : (delta n:ℝ) ≤ (35:ℝ)*d+(s:ℝ)*j+277 := by exact_mod_cast high
  have h₁ : (22:ℝ)*d ≤ (s:ℝ)*w+85 := by exact_mod_cast p
  have h₂ : (s:ℝ)*w ≤ (22:ℝ)*d+t := by exact_mod_cast q
  constructor
  · intro m
    apply le_of_mul_le_mul_left _ sp
    linarith only [u m,mul_le_mul_of_nonneg_left h₁ l,b₁,sb,sa,r,Nat.cast_nonneg (α := ℝ) t]
  intro m
  rw [Nat.cast_sub (by omega : j ≤ w+1),Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_left _ sp
  linarith only [v m,mul_le_mul_of_nonneg_left h₂ l,b₂,sb,mul_le_of_le_one_left (Nat.cast_nonneg t) r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
