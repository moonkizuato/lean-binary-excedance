module
public import WordBases.FoldFrequencyCount

/-! A 48-entry correction suffices for the exact sum of all complete progression lengths. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def correction (d : ℕ) : ℕ :=
  ([3,2,2,0,2,2,3,5,5,6,5,5,6,5,5,6,8,8,9,8,8,9,11,11,9,8,8,9,8,8,6,5,5,3,2,2,3,5,5,6,5,5,3,5,5,3,2,2][d%48]?).getD 0

def loRem (d : ℕ) := (27*(d%48)^2+31+39*(d%48))%48
def hiRem (d : ℕ) := (27*(d%48)^2+17+23*(d%48))%48

theorem table :
    ∀ i : Fin 48, correction i.val ≤ 11 ∧
    16*correction (i.val+1)+hiRem (i.val+1) =
      16*correction i.val+loRem (i.val+1)+2 := by
  decide

theorem periodic (d : ℕ) :
    correction d ≤ 11 ∧ 16*correction (d+1)+hiRem (d+1)=
      16*correction d+loRem (d+1)+2 := by
  have s := table ⟨d%48,by omega⟩
  have e : (d%48+1)%48=(d+1)%48 := by omega
  dsimp [correction,hiRem,loRem] at s ⊢
  rw [Nat.mod_mod,e] at s
  exact s

theorem left_div (p : 20002 ≤ d) :
    48*left d+105*d+loRem d=27*d^2+31 := by
  have h := beyond p
  have k : (27*d^2+31-105*d)%48=loRem d := by
    have r : 27*d^2+31-105*d+48*(3*d)=27*d^2+31+39*d := by omega
    have f := congrArg (· % 48) r
    rw [Nat.add_mul_mod_self_left] at f
    rw [f,loRem]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  unfold left
  have := Nat.mod_add_div (27*d^2+31-105*d) 48
  omega

theorem right_div (p : 20002 ≤ d) :
    48*right d+73*d+hiRem d=27*d^2+17 := by
  have h := beyond p
  have k : (27*d^2+17-73*d)%48=hiRem d := by
    have r : 27*d^2+17-73*d+48*(2*d)=27*d^2+17+23*d := by omega
    have f := congrArg (· % 48) r
    rw [Nat.add_mul_mod_self_left] at f
    rw [f,hiRem]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  unfold right
  have := Nat.mod_add_div (27*d^2+17-73*d) 48
  omega

theorem step (p : 20001 ≤ d) :
    3*size (d+1)+1+correction d=2*(d+1)+correction (d+1) := by
  have h : 20002 ≤ d+1 := by omega
  have := endpoints h
  have := left_div h
  have := right_div h
  have := (periodic d).2
  unfold size
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
