module
public import WordBases.FoldFrequencyCells

/-! Closed formulas for the two extrema in every cell, including their sharp periodic errors. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def delta (n : ℕ) := 81*count n+10801080027-16*n
def dip (k : ℕ) := 35*(k+1)+loRem (k+1)+27*correction k-117
def peak (k : ℕ) := 57*(k+1)+hiRem (k+1)+27*correction (k+1)-98

theorem offset_table : ∀ i : Fin 48,
    43 ≤ loRem (i.val+1)+27*correction i.val ∧
    loRem (i.val+1)+27*correction i.val ≤ 340 ∧
    41 ≤ hiRem (i.val+1)+27*correction (i.val+1) ∧
    hiRem (i.val+1)+27*correction (i.val+1) ≤ 342 ∧
    27*correction i.val+39 ≤ 58+hiRem (i.val+1)+27*correction (i.val+1) := by
  decide

theorem offsets (k : ℕ) :
    43 ≤ loRem (k+1)+27*correction k ∧
    loRem (k+1)+27*correction k ≤ 340 ∧
    41 ≤ hiRem (k+1)+27*correction (k+1) ∧
    hiRem (k+1)+27*correction (k+1) ≤ 342 ∧
    27*correction k+39 ≤ 58+hiRem (k+1)+27*correction (k+1) := by
  have s := offset_table ⟨k%48,by omega⟩
  have e : (k%48+1)%48=(k+1)%48 := by omega
  dsimp [correction,hiRem,loRem] at s ⊢
  rw [Nat.mod_mod,e] at s
  exact s

theorem limits (p : 20001 ≤ k) :
    35*(k+1) ≤ dip k+74 ∧ dip k ≤ 35*(k+1)+223 ∧
    57*(k+1) ≤ peak k+57 ∧ peak k ≤ 57*(k+1)+244 ∧ dip k < peak k := by
  have := offsets k
  unfold dip peak
  omega

theorem dip_id (p : 20001 ≤ k) :
    dip k+16*turn (k+1)+81=27*k^2+27*correction k := by
  have := turn_eq (show 20002 ≤ k+1 by omega)
  have e : (k+1)^2=k^2+2*k+1 := by ring
  unfold dip
  omega

theorem peak_id (p : 20001 ≤ k) :
    peak k+16*last (k+1)+81=27*(k+1)^2+27*correction (k+1) := by
  have := last_eq (show 20002 ≤ k+1 by omega)
  unfold peak
  omega

theorem extremal_step (p : 20001 ≤ k) :
    peak k+16*last (k+1)=dip k+16*turn (k+1)+81*size (k+1) := by
  have := peak_id p
  have := dip_id p
  have := step p
  have e : (k+1)^2=k^2+2*k+1 := by ring
  omega

theorem falling_bound (p : 20001 ≤ k) (a : cap k < n) :
    dip k+16*turn (k+1)+39 ≤ peak k+16*n := by
  have := dip_id p
  have := cap_bounds p
  have := (offsets k).2.2.2.2
  unfold peak
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
