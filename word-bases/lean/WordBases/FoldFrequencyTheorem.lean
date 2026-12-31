module
public import WordBases.FoldFrequencySharp

/-! Joint limit of the early-change indicator and its rescaled counting error. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem proportion_error (h : startN ≤ n) :
    |(count n:ℝ)-16/81*sampleSize n| ≤ ((nominalWidth n+1:ℕ):ℝ) := by
  obtain ⟨a,b⟩ := finite_error h
  have c : 81*(count n:ℝ) ≤ 16*(sampleSize n:ℝ)+58*((nominalWidth n+1:ℕ):ℝ) := by
    exact_mod_cast a
  have d : 16*(sampleSize n:ℝ) ≤ 81*(count n:ℝ)+20*((nominalWidth n+1:ℕ):ℝ) := by
    exact_mod_cast b
  have t := Nat.cast_nonneg (α := ℝ) (nominalWidth n+1)
  rw [abs_le]
  constructor <;> linarith only [c,d,t]

theorem product_error (h : startN ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(markedCount x n:ℝ)-16/81*x*sampleSize n| ≤ 17*((nominalWidth n+1:ℕ):ℝ) ∧
    |(missBelow x n:ℝ)-65/81*x*sampleSize n| ≤ 93*((nominalWidth n+1:ℕ):ℝ) := by
  have a := mul_le_mul_of_nonneg_left (proportion_error h) l
  have b := mul_le_of_le_one_left (Nat.cast_nonneg (nominalWidth n+1)) r
  have t := a.trans b
  rw [← abs_of_nonneg l,← abs_mul] at t
  have u := marked_error h l r
  have v := miss_error h l r
  have e : (sampleSize n:ℝ)=(count n:ℝ)+missCount n := by exact_mod_cast (split_all n x).1
  rw [abs_le] at t u v
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [t.1,t.2,u.1,u.2,v.1,v.2,congrArg (fun y : ℝ => x*y) e]

theorem joint_rate (h : 1350000000 ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(count n:ℝ)/sampleSize n-16/81| ≤ 2/radius n ∧
    |(markedCount x n:ℝ)/sampleSize n-16/81*x| ≤ 34/radius n ∧
    |(missBelow x n:ℝ)/sampleSize n-65/81*x| ≤ 186/radius n := by
  obtain ⟨p,_,v⟩ := sample_large h
  obtain ⟨u,w⟩ := product_error p l r
  have q : |(count n:ℝ)-16/81*sampleSize n| ≤ 1*((nominalWidth n+1:ℕ):ℝ) := by
    rw [one_mul]
    exact proportion_error p
  have a := rate p v q (by norm_num)
  have b := rate p v u (by norm_num)
  have c := rate p v w (by norm_num)
  rw [show (1:ℝ)*(↑(2:ℕ):ℝ)=2 by norm_num] at a
  rw [show (17:ℝ)*(↑(2:ℕ):ℝ)=34 by norm_num] at b
  rw [show (93:ℝ)*(↑(2:ℕ):ℝ)=186 by norm_num] at c
  exact ⟨a,b,c⟩

theorem joint_limit (p : 0 < y) :
    ∃ N : ℕ, startN ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |(count n:ℝ)/sampleSize n-16/81| < y ∧
        |(markedCount x n:ℝ)/sampleSize n-16/81*x| < y ∧
        |(missBelow x n:ℝ)/sampleSize n-65/81*x| < y := by
  obtain ⟨M,t,g⟩ := radius_grows (186/y)
  refine ⟨max M 1350000000,by omega,?_⟩
  intro n h x l r
  obtain ⟨w,u,v⟩ := joint_rate (show 1350000000 ≤ n by omega) l r
  have s := (radius_spec (t.trans (show M ≤ n by omega))).1
  have z : 186/radius n < y := by
    rw [div_lt_iff₀ s,mul_comm]
    exact (div_lt_iff₀ p).mp (g n (by omega))
  exact ⟨w.trans_lt ((div_le_div_of_nonneg_right (by norm_num) s.le).trans_lt z),
    u.trans_lt ((div_le_div_of_nonneg_right (by norm_num) s.le).trans_lt z),v.trans_lt z⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
