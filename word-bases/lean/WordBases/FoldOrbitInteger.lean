module
public import WordBases.FoldOrbitEndpoints

/-! Integer square roots recover both endpoint gaps without approximating any real weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def nominalWidth (n : ℕ) := (57+Nat.sqrt (1728*n+1305))/54
def actualWidth (n : ℕ) := (89+Nat.sqrt (1728*n+4465))/54

def nominalIndex (n : ℕ) := (n+2-nominalWidth n)/3
def actualIndex (n : ℕ) := (n+2-actualWidth n)/3

theorem sqrt_test {b c t : ℕ} (s : b^2+1728*n=t+108*(c+1)) (h : c < 16*n) (d : ℕ) :
    (b+Nat.sqrt t)/54 < d ↔ b*d+16*n ≤ 27*d^2+c := by
  by_cases p : b ≤ 54*d
  · let j := 54*d-b
    have a : j+b=54*d := Nat.sub_add_cancel p
    have k : (b+Nat.sqrt t)/54 < d ↔ Nat.sqrt t < j := by omega
    rw [k,Nat.sqrt_lt']
    have v : j^2+108*(b*d)=2916*d^2+b^2 := by
      have r := congrArg (fun w : ℕ => w^2) a
      have u := congrArg (fun w : ℕ => w*b) a
      linarith only [r,u]
    omega
  have a := Nat.mul_le_mul_right d (show 54*d ≤ b by omega)
  have r : 27*d^2 ≤ b*d := by nlinarith only [a]
  omega

theorem width_floor (h : Zone n z) (j : ℕ)
    (p : ∀ d : ℕ, j < d ↔ width n z < (d:ℝ)) :
    ⌊width n z⌋₊=j := by
  have l := width_large h
  have t : 0 ≤ width n z := by linarith only [l]
  have u : ⌊width n z⌋₊ < j+1 := (Nat.floor_lt t).mpr ((p _).mp (Nat.lt_succ_self j))
  have r : ¬ ⌊width n z⌋₊ < j := by rw [Nat.floor_lt t,← p j];exact lt_irrefl _
  omega

theorem integer_widths (h : startN ≤ n) :
    ⌊width n (nominal n)⌋₊=nominalWidth n ∧
    ⌊width n (threshold n 2)⌋₊=actualWidth n := by
  have g := long h
  constructor
  · apply width_floor (nominal_spec h).1
    intro d
    rw [nominal_test h,nominalWidth]
    apply sqrt_test <;> omega
  apply width_floor (second h).2.1
  intro d
  rw [actual_test h,actualWidth]
  apply sqrt_test <;> omega

theorem round_index (h : Zone n z) :
    index n z=(n+2-⌊width n z⌋₊)/3 := by
  have p := cut_pos h
  have g : 0 ≤ width n z := by linarith only [width_large h]
  have a := Nat.floor_le g
  have b := Nat.lt_floor_add_one (width n z)
  have d : cut n z ≤ (index n z:ℝ) := Nat.le_ceil _
  have e : (index n z:ℝ) < cut n z+1 := Nat.ceil_lt_add_one p.le
  have k : n ≤ 3*index n z+⌊width n z⌋₊ := by
    have f : (n:ℝ) < 3*(index n z:ℝ)+⌊width n z⌋₊+1 := by
      rw [width] at b ⊢
      linarith only [b,d]
    have v : n < 3*index n z+⌊width n z⌋₊+1 := by exact_mod_cast f
    omega
  have t : 3*index n z+⌊width n z⌋₊ < n+3 := by
    have f : 3*(index n z:ℝ)+⌊width n z⌋₊ < n+3 := by
      rw [width] at a ⊢
      linarith only [a,e]
    exact_mod_cast f
  omega

theorem endpoint_indices (h : startN ≤ n) :
    index n (nominal n)=nominalIndex n ∧ index n (threshold n 2)=actualIndex n := by
  rw [round_index (nominal_spec h).1,round_index (second h).2.1,
    (integer_widths h).1,(integer_widths h).2]
  exact ⟨rfl,rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
