module
public import WordBases.FoldFrequencyJoint

/-! Uniform limits conditional on occurrence and on nonoccurrence of the early change. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def misses (n : ℕ) := (Icc startN n).filter fun m => (early m).ncard=0
def missCount (n : ℕ) := (misses n).card
def missBelow (x : ℝ) (n : ℕ) := ((misses n).filter (below x)).card

theorem partition (n : ℕ) :
    Ioc 675000000 n=lengths n ∪ misses n ∧ Disjoint (lengths n) (misses n) := by
  unfold lengths misses
  constructor
  · ext m
    rw [mem_union,mem_filter,mem_filter,mem_Icc,mem_Ioc]
    by_cases h : startN ≤ m
    · have := at_most_one h
      unfold startN at *
      omega
    unfold startN at *
    omega
  apply disjoint_left.mpr
  intro m a b
  have := (mem_filter.mp a).2
  have := (mem_filter.mp b).2
  omega

theorem split_all (n : ℕ) (x : ℝ) :
    sampleSize n=count n+missCount n ∧ belowCount x n=markedCount x n+missBelow x n := by
  obtain ⟨e,r⟩ := partition n
  constructor
  · refine (Nat.card_Ioc 675000000 n).symm.trans ?_
    rw [e,card_union_of_disjoint r]
    rfl
  rw [belowCount,number,e,filter_union,card_union_of_disjoint (disjoint_filter_filter r)]
  rfl

theorem miss_error (h : startN ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(missBelow x n:ℝ)-x*missCount n| ≤ 92*((nominalWidth n+1:ℕ):ℝ) := by
  have t := uniform_error h l r
  have u := marked_error h l r
  obtain ⟨a,b⟩ := split_all n x
  rw [a,b,Nat.cast_add,Nat.cast_add,abs_le] at t
  rw [abs_le] at u ⊢
  constructor <;> linarith only [t.1,t.2,u.1,u.2]

theorem denominators (h : 2025000000 ≤ n) :
    startN ≤ n ∧ n ≤ 10*count n ∧ n ≤ 2*missCount n := by
  have p : startN ≤ n := by unfold startN; omega
  have g := width_min p
  have a := finite_error p
  have b := (split_all n 0).1
  have r := (cell_square p rfl).1
  have u := Nat.mul_le_mul_right (nominalWidth n+1) (show 20002 ≤ nominalWidth n+1 by omega)
  rw [← pow_two] at u
  unfold sampleSize at *
  omega

theorem rate (h : startN ≤ n) (a : n ≤ w*b)
    (q : |(j:ℝ)-x*b| ≤ C*((nominalWidth n+1:ℕ):ℝ)) (s : 0 ≤ C) :
    |(j:ℝ)/b-x| ≤ (C*w)/radius n := by
  have nd := large h
  have g : (0:ℝ) < b := by
    exact_mod_cast (show 0 < b by
      by_contra! f
      have : b=0 := by omega
      rw [this,Nat.mul_zero] at a
      omega)
  have t := (radius_spec h).1
  have p : ((nominalWidth n+1:ℕ):ℝ)^2 ≤ (w:ℝ)*b := by
    exact_mod_cast ((cell_square h rfl).1.trans a)
  have u := (radius_bounds h rfl).1
  have v := mul_lt_mul_of_pos_right u (t.trans u)
  have r := mul_le_mul_of_nonneg_right q t.le
  have d : radius n*((nominalWidth n+1:ℕ):ℝ) ≤ (w:ℝ)*b := by nlinarith only [p,v]
  rw [div_sub' g.ne',mul_comm (b:ℝ) x,abs_div,abs_of_pos g,div_le_div_iff₀ g t]
  linarith only [r,mul_le_mul_of_nonneg_left d s]

theorem conditioned (h : 2025000000 ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(markedCount x n:ℝ)/count n-x| ≤ 160/radius n ∧
    |(missBelow x n:ℝ)/missCount n-x| ≤ 184/radius n := by
  obtain ⟨p,u,v⟩ := denominators h
  have a := rate p u (marked_error p l r) (by norm_num)
  have b := rate p v (miss_error p l r) (by norm_num)
  rw [show (16:ℝ)*(↑(10:ℕ):ℝ) = 160 by norm_num] at a
  rw [show (92:ℝ)*(↑(2:ℕ):ℝ) = 184 by norm_num] at b
  exact ⟨a,b⟩

theorem simultaneous (p : 0 < y) :
    ∃ N : ℕ, 2025000000 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |cdf n x-x| < y ∧ |(markedCount x n:ℝ)/count n-x| < y ∧
        |(missBelow x n:ℝ)/missCount n-x| < y := by
  obtain ⟨M,t,g⟩ := radius_grows (184/y)
  refine ⟨max M 2025000000,by omega,?_⟩
  intro n h x l r
  have e : 2025000000 ≤ n := by omega
  obtain ⟨u,v⟩ := conditioned e l r
  have w := uniform_rate (show 1350000000 ≤ n by omega) l r
  have s := (radius_spec (t.trans (show M ≤ n by omega))).1
  have z : 184/radius n < y := by
    rw [div_lt_iff₀ s,mul_comm]
    exact (div_lt_iff₀ p).mp (g n (by omega))
  exact ⟨w.trans_lt ((div_le_div_of_nonneg_right (by norm_num) s.le).trans_lt z),
    u.trans_lt ((div_le_div_of_nonneg_right (by norm_num) s.le).trans_lt z),v.trans_lt z⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
