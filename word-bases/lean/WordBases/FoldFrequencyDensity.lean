module
public import WordBases.FoldFrequencyScale

/-! Natural density of lengths with a change between the true and nominal switches. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def sampleSize (n : ℕ) := n-675000000

theorem sampleSize_eq (n : ℕ) :
    sampleSize n=(Icc startN n).card := by
  have f : n-675000000=n+1-675000001 := by omega
  exact f.trans (Nat.card_Icc startN n).symm

theorem finite_error (h : startN ≤ n) :
    81*count n ≤ 16*sampleSize n+58*(nominalWidth n+1) ∧
    16*sampleSize n ≤ 81*count n+20*(nominalWidth n+1) := by
  have := envelope h
  have := delta_add h
  have := width_min h
  have := large h
  unfold sampleSize
  omega

theorem density_error (h : startN ≤ n) :
    |(count n:ℝ)/(n:ℝ)-16/81| < 6700 / radius n := by
  have nd := large h
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have g := (radius_spec h).1
  have e := delta_add h
  have t := envelope h
  have u := width_min h
  have c : (81:ℝ)*count n ≤ 16*(n:ℝ)+540000*((nominalWidth n+1:ℕ):ℝ) := by
    exact_mod_cast (show 81*count n ≤ 16*n+540000*(nominalWidth n+1) by omega)
  have v : 16*(n:ℝ) ≤ 81*(count n:ℝ)+540000*((nominalWidth n+1:ℕ):ℝ) := by
    exact_mod_cast (show 16*n ≤ 81*count n+540000*(nominalWidth n+1) by omega)
  have l : ((nominalWidth n+1:ℕ):ℝ)^2 ≤ n := by exact_mod_cast (cell_square h rfl).1
  have r := (radius_bounds h rfl).1
  have a := mul_lt_mul_of_pos_right r (g.trans r)
  have b := mul_le_mul_of_nonneg_left c g.le
  have w := mul_le_mul_of_nonneg_left v g.le
  rw [abs_lt]
  constructor <;> field_simp <;> nlinarith only [a,b,w,p,l]

theorem density_limit (p : 0 < x) :
    ∃ N : ℕ, startN ≤ N ∧ ∀ n : ℕ, N ≤ n →
      |(count n:ℝ)/(n:ℝ)-16/81| < x := by
  obtain ⟨N,t,r⟩ := radius_grows (6700/x)
  refine ⟨N,t,?_⟩
  intro n h
  have g := t.trans h
  apply (density_error g).trans
  rw [div_lt_iff₀ (radius_spec g).1,mul_comm]
  exact (div_lt_iff₀ p).mp (r n h)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
