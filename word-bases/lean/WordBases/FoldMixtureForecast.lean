module
public import WordBases.FoldMixtureBias
public import WordBases.FoldMixtureVariation

/-! Sum the fixed-correction probabilities evaluated at each individual length. The remaining error is additive in the length interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def Calibrated (f : ℕ → ℝ) (g : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 675000001 ≤ n →
    (g n=count3 n → |discrepancy n-27*f n| ≤ 27/2) ∧
    (|discrepancy n-27*f n| < 27/2 → g n=count3 n)

theorem calibrated (q : Near dft pred) : Calibrated dft pred :=
  fun _ h => ⟨hit_necessary q h,hit_sufficient q h⟩

def expected (f : ℕ → ℝ) (i j : ℕ) : ℝ := ∑ n ∈ Ioc i j, success (f n)

def deviation (f : ℕ → ℝ) (g : ℕ → ℤ) (i j : ℕ) : ℝ := hits g i j-expected f i j

theorem constant_sum (x : ℝ) (h : i ≤ j) :
    (∑ _n ∈ Ioc i j, x) = ((j:ℝ)-i)*x := by
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h]

theorem success_nonneg (z : ℝ) : 0 ≤ success z :=
  sub_nonneg.mpr (law_mono (by linarith : 27*z-27/2 ≤ 27*z-27/2+27))

theorem expect_range (f : ℕ → ℝ) (h : i ≤ j) :
    0 ≤ expected f i j ∧ expected f i j ≤ ((j:ℝ)-i)*(40/93) := by
  refine ⟨sum_nonneg fun _ _ => success_nonneg _,?_⟩
  rw [← constant_sum _ h]
  exact sum_le_sum fun _ _ => success_bound _

theorem deviation_add (f : ℕ → ℝ) (g : ℕ → ℤ) (a : i ≤ j) (b : j ≤ k) :
    deviation f g i k=deviation f g i j+deviation f g j k := by
  have d : Disjoint (Ioc i j) (Ioc j k) := by
    rw [disjoint_left]
    exact fun _ p q => (mem_Ioc.mp q).1.not_ge (mem_Ioc.mp p).2
  rw [deviation,deviation,deviation,hits_add g a b,expected,← Ioc_union_Ioc_eq_Ioc a b,
    Finset.sum_union d,expected,expected]
  ring

theorem deviation_size (f : ℕ → ℝ) (g : ℕ → ℤ) (h : i ≤ j) :
    |deviation f g i j| ≤ (j:ℝ)-i := by
  obtain ⟨l,r⟩ := expect_range f h
  have a : 0 ≤ hits g i j := Nat.cast_nonneg _
  have b := hits_le g h
  rw [deviation,abs_le]
  constructor <;> linarith only [l,r,a,b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
