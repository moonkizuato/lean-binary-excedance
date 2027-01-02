module
public import WordBases.FoldMixtureTrim

/-! Monotone segments can have arbitrarily large slopes. After projection each segment consumes at most five units of variation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def OneWay (f : ℕ → ℝ) (i j : ℕ) : Prop :=
  (∀ n : ℕ, i ≤ n → n < j → f n ≤ f (n+1)) ∨
  (∀ n : ℕ, i ≤ n → n < j → f (n+1) ≤ f n)

theorem segment_bound (h : 675000001 ≤ i) (p : i ≤ j) (q : OneWay dft i j) :
    variation (fun n => trim (dft n)) j - variation (fun n => trim (dft n)) i ≤ 5 := by
  rw [var_split _ h p]
  rcases q with q|q
  · have t := sum_Ico_sub (fun n => trim (dft n)) p
    refine le_trans (b:=trim (dft j)-trim (dft i)) ?_
      (by linarith only [(trim_range (dft i)).1,(trim_range (dft j)).2])
    rw [← t]
    refine sum_le_sum fun n e => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp e
    exact (abs_of_nonneg (sub_nonneg.mpr (trim_mono (q n a b)))).le
  have t := sum_Ico_sub (fun n => -trim (dft n)) p
  refine le_trans (b:= -trim (dft j)- -trim (dft i)) ?_
    (by linarith only [(trim_range (dft i)).2,(trim_range (dft j)).1])
  rw [← t]
  refine sum_le_sum fun n e => ?_
  obtain ⟨a,b⟩ := mem_Ico.mp e
  rw [abs_of_nonpos (sub_nonpos.mpr (trim_mono (q n a b)))]
  exact le_of_eq (by ring)

inductive InPieces (f : ℕ → ℝ) : ℕ → ℕ → Prop where
  | start : InPieces f 675000001 0
  | step {j k l : ℕ} : InPieces f j k → j ≤ l → OneWay f j l → InPieces f l (k+1)

theorem pieces_bound (a : InPieces dft M k) :
    675000001 ≤ M ∧ variation (fun n => trim (dft n)) M ≤ 5*(k:ℝ) := by
  induction a with
  | start => exact ⟨le_rfl,by simp [variation]⟩
  | step _ e q ih =>
    refine ⟨ih.1.trans e,?_⟩
    rw [Nat.cast_succ]
    linarith only [ih.2,segment_bound ih.1 e q]

theorem pieces_upper (h : InPieces dft M k) (q : Near dft pred) :
    hits pred 675000000 M ≤ sampleSize M*(40/93)+
      (600+475*(k:ℝ))*(groupIndex M:ℝ) := by
  obtain ⟨l,r⟩ := pieces_bound h
  refine (moving_upper l (trim_valid (calibrated q))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (groupIndex M))]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
