module
public import WordBases.FoldFrequencySelect

/-! Certified counts and inverse queries, including the first inter-block jump and trillion-scale examples. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem square_interval (u : k^2 ≤ n) (v : n < (k+1)^2) : Nat.sqrt n=k := by
  have t := Nat.sqrt_lt'.mpr v
  have a := mt Nat.sqrt_lt'.mp u.not_gt
  omega

theorem first_hits :
    nth 1=675023749 ∧ nth 13334=675063748 ∧ nth 13335=675091253 := by
  have a : coarse 1=20001 := square_interval (by decide) (by decide)
  have b : coarse 13334=20001 := square_interval (by decide) (by decide)
  have c : coarse 13335=20002 := square_interval (by decide) (by decide)
  unfold nth label
  simp only [a,b,c]
  decide

theorem first_early :
    startN ≤ 675023749 ∧ (early 675023749).ncard=1 ∧
    ∀ n : ℕ, startN ≤ n → n < 675023749 → (early n).ncard=0 := by
  obtain ⟨_,h,_⟩ := (nth_characterization (by decide : 0 < 1)).mp first_hits.1
  refine ⟨by decide,h,?_⟩
  intro n p q
  have := (nth_le (n := n) (by decide : 0 < 1))
  rw [first_hits.1] at this
  have := at_most_one p
  by_contra! e
  have := inverse p (by omega)
  rw [evaluate_eq] at this
  omega

theorem trillion_count :
    count 1000000000000=197397852656 ∧ count 1000000000001=197397852657 := by
  have a : Nat.sqrt (1728*1000000000000+1305)=41569219 := square_interval (by decide) (by decide)
  have b : Nat.sqrt (1728*1000000000001+1305)=41569219 := square_interval (by decide) (by decide)
  simp only [← evaluate_eq,evaluate,nominalWidth,a,b]
  decide

theorem trillion_hit :
    nth 1000000000000=5063170598826 ∧
    (early 5063170598826).ncard=1 ∧ count 5063170598826=1000000000000 := by
  have t : coarse 1000000000000=1732166 := square_interval (by decide) (by decide)
  have e : nth 1000000000000=5063170598826 := by
    unfold nth label
    simp only [t]
    decide
  refine ⟨e,?_⟩
  have h := (nth_spec (by decide : 0 < 1000000000000)).2
  rwa [e] at h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
