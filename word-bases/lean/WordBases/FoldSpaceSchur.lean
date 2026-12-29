module
public import WordBases.FoldMomentExamples

/-! Weighted Cauchy inequality and a finite Schur test. The positive vector is chosen on the column side. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r : ℕ}

variable {ι κ : Type*}

theorem pair_bound {a b : K} (ha : 0 < a) (hb : 0 < b) (x y : K) :
    2*x*y ≤ a*(y^2/b)+b*(x^2/a) := by
  have h : a*b*(2*x*y) ≤ a^2*y^2+b^2*x^2 := by
    nlinarith only [sq_nonneg (a*y-b*x)]
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  refine h.trans_eq ?_
  rw [mul_add]
  congr 1
  · rw [← mul_assoc,show a*b*a=a^2*b by ring,mul_assoc,mul_div_cancel₀ _ hb.ne']
  · rw [← mul_assoc,show a*b*b=b^2*a by ring,mul_assoc,mul_div_cancel₀ _ ha.ne']

theorem weighted (s : Finset ι) (u k f : ι → K)
    (hu : ∀ i ∈ s, 0 < u i) (hk : ∀ i ∈ s, 0 ≤ k i) :
    (∑ i ∈ s, k i*f i)^2 ≤ (∑ i ∈ s, k i*u i)*(∑ i ∈ s, k i*(f i^2/u i)) := by
  let a i := k i * f i
  let b i := k i * u i
  let c i := k i * (f i^2/u i)
  have h : (∑ i ∈ s, ∑ j ∈ s, 2*a i*a j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (b i*c j+c i*b j) := by
    refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
    have r := mul_le_mul_of_nonneg_left (pair_bound (hu i hi) (hu j hj) (f i) (f j))
      (mul_nonneg (hk i hi) (hk j hj))
    dsimp [a,b,c]
    convert r using 1 <;> ring
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at h
  change (∑ i ∈ s, a i)^2 ≤ (∑ i ∈ s, b i)*(∑ i ∈ s, c i)
  linarith only [h]

theorem schur (s : Finset ι) (t : Finset κ) (g : ι → κ → K) (u : κ → K)
    (v : ι → K) (P : K) (f : κ → K) (hu : ∀ j ∈ t, 0 < u j)
    (hg : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ g i j)
    (row : ∀ i ∈ s, (∑ j ∈ t, g i j*u j) ≤ v i)
    (col : ∀ j ∈ t, (∑ i ∈ s, g i j*v i) ≤ P*u j) :
    (∑ i ∈ s, (∑ j ∈ t, g i j*f j)^2) ≤ P*∑ j ∈ t, f j^2 := by
  calc
    _ ≤ ∑ i ∈ s, v i * ∑ j ∈ t, g i j * (f j^2/u j) := by
      refine sum_le_sum (fun i hi => (weighted t u (g i) f hu (hg i hi)).trans ?_)
      exact mul_le_mul_of_nonneg_right (row i hi) (sum_nonneg (fun j hj =>
        mul_nonneg (hg i hi j hj) (div_nonneg (sq_nonneg _) (hu j hj).le)))
    _ = ∑ j ∈ t, (∑ i ∈ s, g i j*v i) * (f j^2/u j) := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum (fun j hj => ?_)
      have u' := hu j hj
      calc
        _ ≤ P*u j * (f j^2/u j) :=
          mul_le_mul_of_nonneg_right (col j hj) (div_nonneg (sq_nonneg _) u'.le)
        _ = _ := by rw [mul_assoc,mul_div_cancel₀ _ u'.ne']

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
