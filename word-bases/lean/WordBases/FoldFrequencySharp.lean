module
public import WordBases.FoldFrequencyCluster

/-! The four constants in the cell envelopes are attained on explicit infinite progressions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem residues (e : k%48=r%48) :
    loRem (k+1)+27*correction k=loRem (r+1)+27*correction r ∧
    hiRem (k+1)+27*correction (k+1)=hiRem (r+1)+27*correction (r+1) := by
  have f : (k+1)%48=(r+1)%48 := by omega
  unfold loRem hiRem correction
  rw [e,f]
  exact ⟨rfl,rfl⟩

theorem lower_attained (p : 20001 ≤ k) (e : k%48=3) :
    delta (turn (k+1))+74=35*(k+1) := by
  have u := (residues (r := 3) (show k%48=3%48 by omega)).1
  have q : loRem (3+1)+27*correction 3=43 := by decide
  rw [(attained p).1,dip]
  omega

theorem peak_lower_attained (p : 20001 ≤ k) (e : k%48=2) :
    delta (last (k+1))+57=57*(k+1) := by
  have u := (residues (r := 2) (show k%48=2%48 by omega)).2
  have q : hiRem (2+1)+27*correction (2+1)=41 := by decide
  rw [(attained p).2,peak]
  omega

theorem upper_attained (p : 20001 ≤ k) (e : k%48=22) :
    delta (turn (k+1))=35*(k+1)+223 ∧ delta (last (k+1))=57*(k+1)+244 := by
  have u := residues (r := 22) (show k%48=22%48 by omega)
  have a : loRem (22+1)+27*correction 22=340 := by decide
  have b : hiRem (22+1)+27*correction (22+1)=342 := by decide
  rw [(attained p).1,(attained p).2,dip,peak]
  omega

theorem sharp (B : ℕ) :
    ∃ i j k : ℕ, max B 20001 ≤ i ∧ i < j ∧ j < k ∧
      delta (last (i+1))+57=57*(i+1) ∧
      delta (turn (j+1))+74=35*(j+1) ∧
      delta (turn (k+1))=35*(k+1)+223 ∧ delta (last (k+1))=57*(k+1)+244 := by
  refine ⟨48*(B+417)+2,48*(B+417)+3,48*(B+417)+22,by omega,by omega,by omega,
    peak_lower_attained (by omega) (by omega),lower_attained (by omega) (by omega),
    upper_attained (by omega) (by omega)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
