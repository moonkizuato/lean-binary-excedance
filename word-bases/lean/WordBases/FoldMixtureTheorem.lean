module
public import WordBases.FoldMixtureAddresses
public import WordBases.FoldMixtureLimits
public import WordBases.FoldMixtureMinimax
public import WordBases.FoldMixtureRate

/-! Main results for the count of three-point exceptions. Lengths are sampled uniformly, including the first admissible length. Perfect fitting allows the fitted correction to depend on the data. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem distribution (h : 1350000000 ≤ M) (x : ℝ) :
    (M:ℝ)*(cdf M x-law x)^2 < 6400 ∧
    law x+law (54-x)=1 ∧ (law x=1/2 ↔ x=27) ∧
    ∃ B : ℕ, M ≤ B ∧ 1 < 64*(B:ℝ)*(cdf B 18-law 18)^2 := by
  obtain ⟨B,u,_,v⟩ := sharp_cdf M
  exact ⟨cdf_square h x,mirror x,median_iff x,B,u,v⟩

theorem optimal_corrections (h : 1350000000 ≤ M) (q : Near (fun _ => z) pred) :
    (M:ℝ)*(fraction pred M-success z)^2 < 25600 ∧ success z ≤ 40/93 ∧
    (success z=40/93 ↔ 17/18 ≤ z ∧ z ≤ 19/18) ∧
    (radius z=53/27 ↔ z=1) ∧
    ∃ n : ℕ, M ≤ n ∧ 2 ≤ |(count3 n:ℤ)-pred n| := by
  obtain ⟨n,a,_,b⟩ := miss_twice z q M
  exact ⟨fraction_error h q,success_bound _,success_iff _,(best_radius _).2,n,a,b⟩

theorem best_monotone (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M →
      40/93-u < fraction (rounded (fun _ => 1)) M ∧
      ∀ (f : ℕ → ℝ) (g : ℕ → ℤ), OneWay f 675000001 M → Near f g →
        fraction g M < 40/93+u := by
  obtain ⟨i,a⟩ := uniform_success hu
  obtain ⟨j,b⟩ := uniform_monotone hu
  refine ⟨max i j,fun M e => ⟨?_,(b M (by omega)).2⟩⟩
  have v := (a M (by omega)).2 1 _ (rounded_near _)
  rw [unit_shift,abs_lt] at v
  linarith only [v]

theorem adaptive_cost (h : 1350000000 ≤ M) (q : Near dft pred) :
    |hits pred 675000000 M-expected dft 675000000 M| ≤
      (600+95*variation dft M)*(groupIndex M:ℝ) ∧
    (∀ u : ℝ, 0 < u → 40/93+u ≤ fraction pred M → 24 ≤ u*(groupIndex M:ℝ) →
      u^2*(M:ℝ) ≤ 1760*variation dft M^2) ∧
    Fits (chosen directions follow) M ∧ 27*variation follow M^2 < 1225*((M:ℝ)-1) :=
  ⟨moving_estimate (by omega) (calibrated q),fun _ v => variation_necessary h q v.le,
    fun _ p _ => directions_fit p,tracking_upper (by omega)⟩

theorem least_cost (h : 675000001 ≤ M) :
    Tracks follow M ∧ (∀ f : ℕ → ℝ, Tracks f M → variation follow M ≤ variation f M) ∧
    |variation follow M -
      (70/27*(forecast M 2-67500)-(961/27)*harmonicTail (tick M 2))| < 4 ∧
    (∀ k : ℕ, horizon k ≤ M → (Attains k M ↔ 62 ∣ k)) ∧
    ((∀ k : ℕ, 0 < k → k < 62 → ¬ Attains k M) ↔ 675580128 ≤ M) :=
  ⟨follow_tracks M,fun _ => optimal_tracking h,anytime_approximation h,
    fun _ => period_criterion,period_threshold M⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
