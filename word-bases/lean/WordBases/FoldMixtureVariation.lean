module
public import WordBases.FoldMixtureInterval

/-! Cumulative absolute changes of a varying correction, measured from the first admissible length. Local oscillations are controlled by increments of the variation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def variation (f : ℕ → ℝ) (M : ℕ) :=
  ∑ n ∈ Ico 675000001 M, |f (n+1)-f n|

theorem var_nonneg (f : ℕ → ℝ) (M : ℕ) : 0 ≤ variation f M :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem var_split (f : ℕ → ℝ) (p : 675000001 ≤ i) (q : i ≤ j) :
    variation f j - variation f i = ∑ n ∈ Ico i j, |f (n+1)-f n| := by
  unfold variation
  rw [← sum_Ico_consecutive (fun n => |f (n+1)-f n|) p q,add_sub_cancel_left]

theorem var_change (f : ℕ → ℝ) (p : 675000001 ≤ i) (q : i ≤ j) :
    |f j-f i| ≤ variation f j - variation f i := by
  rw [var_split f p q,← sum_Ico_sub f q]
  exact abs_sum_le_sum_abs ..

theorem var_le (f : ℕ → ℝ) (p : 675000001 ≤ i) (q : i ≤ j) :
    variation f i ≤ variation f j :=
  sub_nonneg.mp ((abs_nonneg _).trans (var_change f p q))

theorem var_on_interval (f : ℕ → ℝ) (p : 675000001 ≤ i)
    (l : i ≤ k) (r : k ≤ j) (u : i ≤ n) (v : n ≤ j) :
    f n-f k ≤ variation f j-variation f i := by
  have a := var_le f p l
  have b := var_le f (p.trans l) r
  have c := var_le f p u
  have d := var_le f (p.trans u) v
  rcases le_total k n with h|h
  · linarith only [a,d,(abs_le.mp (var_change f (p.trans l) h)).2]
  linarith only [b,c,(abs_le.mp (var_change f (p.trans u) h)).1]

theorem var_band (f : ℕ → ℝ) (p : 675000001 ≤ i) (q : i ≤ j) :
    ∃ z : ℝ, ∀ n : ℕ, i ≤ n → n ≤ j →
      z ≤ f n ∧ f n ≤ z+(variation f j-variation f i) := by
  obtain ⟨k,b,s⟩ := exists_min_image (Icc i j) f ⟨i,mem_Icc.mpr ⟨le_rfl,q⟩⟩
  obtain ⟨l,r⟩ := mem_Icc.mp b
  refine ⟨f k,fun n u v => ⟨s n (mem_Icc.mpr ⟨u,v⟩),?_⟩⟩
  linarith only [var_on_interval f p l r u v]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
