module
public import WordBases.FoldFrequencyHalves

/-! A uniform finite-sample distribution theorem, with an explicit bound valid for all cut levels. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def belowCount (x : ℝ) (n : ℕ) := number (below x) 675000000 n
def cdf (n : ℕ) (x : ℝ) := (belowCount x n:ℝ)/(sampleSize n:ℝ)

theorem first_width : cap 20002-675000000 ≤ 72000 := by decide

theorem cap_error (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    error (below x) x 675000000 (cap k) ≤ 72*(k:ℝ) := by
  induction k,p using Nat.le_induction with
  | base =>
    apply (trivial_error l r _ _ _).trans
    have f : ((cap 20002-675000000:ℕ):ℝ) ≤ 72000 := by exact_mod_cast first_width
    exact f.trans (by norm_num)
  | succ k p ih =>
    have a : 675000000 ≤ cap k := by have := large (cap_long p);omega
    have q := cap_increasing (show 20001 ≤ k by omega)
    apply (split_error _ _ a q.le).trans
    apply (add_le_add ih (cell_error p l r)).trans
    push_cast
    linarith only

theorem uniform_error (h : startN ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(belowCount x n:ℝ)-x*sampleSize n| ≤ 76*((nominalWidth n+1:ℕ):ℝ) := by
  change error (below x) x 675000000 n ≤ _
  obtain ⟨a,b⟩ := current_cell h
  have t := width_min h
  by_cases g : 20002 ≤ nominalWidth n
  · have z : 675000000 ≤ cap (nominalWidth n) := by have := large (cap_long g);omega
    apply (split_error _ _ z a.le).trans
    apply (add_le_add (cap_error g l r) (trivial_error l r _ _ _)).trans
    have j : n-cap (nominalWidth n) ≤ 4*(nominalWidth n+1) := by
      have := size_of_cell t
      omega
    have u : ((n-cap (nominalWidth n):ℕ):ℝ) ≤ 4*((nominalWidth n+1:ℕ):ℝ) := by exact_mod_cast j
    push_cast at u ⊢
    linarith only [u]
  have e : nominalWidth n+1=20002 := by omega
  rw [e] at b ⊢
  apply (trivial_error l r _ _ _).trans
  have u : ((n-675000000:ℕ):ℝ) ≤ 72000 := by
    exact_mod_cast ((Nat.sub_le_sub_right b 675000000).trans first_width)
  exact u.trans (by norm_num)

theorem sample_large (h : 1350000000 ≤ n) :
    startN ≤ n ∧ 0 < sampleSize n ∧ n ≤ 2*sampleSize n := by
  unfold startN sampleSize
  omega

theorem uniform_rate (h : 1350000000 ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |cdf n x-x| ≤ 152/radius n := by
  obtain ⟨p,t,b⟩ := sample_large h
  have g : (0:ℝ) < sampleSize n := by exact_mod_cast t
  have q := (radius_spec p).1
  have s : ((nominalWidth n+1:ℕ):ℝ)^2 ≤ 2*(sampleSize n:ℝ) := by
    exact_mod_cast ((cell_square p rfl).1.trans b)
  have u := (radius_bounds p rfl).1
  have v := mul_lt_mul_of_pos_right u (q.trans u)
  have a := mul_le_mul_of_nonneg_right (uniform_error p l r) q.le
  unfold cdf
  rw [div_sub' g.ne',mul_comm (sampleSize n:ℝ) x,abs_div,abs_of_pos g,div_le_div_iff₀ g q]
  nlinarith only [a,s,v]

theorem uniform_law (p : 0 < y) :
    ∃ N : ℕ, startN ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |cdf n x-x| < y := by
  obtain ⟨M,t,g⟩ := radius_grows (152/y)
  refine ⟨max M 1350000000,by omega,?_⟩
  intro n h x l r
  have e : 1350000000 ≤ n := by omega
  apply (uniform_rate e l r).trans_lt
  rw [div_lt_iff₀ (radius_spec (sample_large e).1).1,mul_comm]
  exact (div_lt_iff₀ p).mp (g n (by omega))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
