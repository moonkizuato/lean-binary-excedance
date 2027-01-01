module
public import WordBases.FoldAdvanceOpen

/-! The integers near any one square occupy a short consecutive interval of lengths. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def bandAt (r j M : ℕ) : Finset ℕ :=
  (Icc (size r) M).filter fun n => |((n:ℝ)-1)*junction r-(j:ℝ)^2| ≤ buffer r

def exceptions (r M : ℕ) : Finset ℕ := by
  classical
  exact (Icc (size r) M).filter fun n => ¬Separated n r

theorem mem_exceptions {M : ℕ} : n ∈ exceptions r M ↔
    size r ≤ n ∧ n ≤ M ∧ ¬Separated n r := by
  classical
  simp only [exceptions,mem_filter,mem_Icc,and_assoc]

theorem mem_band {M : ℕ} : n ∈ bandAt r j M ↔
    size r ≤ n ∧ n ≤ M ∧ |((n:ℝ)-1)*junction r-(j:ℝ)^2| ≤ buffer r := by
  simp only [bandAt,mem_filter,mem_Icc,and_assoc]

theorem band_diameter {M : ℕ} (hr : 2 ≤ r)
    (p : n ∈ bandAt r j M) (q : m ∈ bandAt r j M) : n < m+60*(r+2)^2 := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have g : 3/2*((r:ℝ)+2) < junction r := by linarith only [junction_margin hr,h]
  have a := (abs_le.mp (mem_band.mp p).2.2).2
  have b := (abs_le.mp (mem_band.mp q).2.2).1
  unfold buffer at a b
  have s := mul_lt_mul_of_pos_left g (show 0 < 60*((r:ℝ)+2)^2 by positivity)
  have c : (n:ℝ) < m+60*((r:ℝ)+2)^2 := by
    apply lt_of_mul_lt_mul_right _ (junction_pos (by omega : 0 < r)).le
    linarith only [a,b,s]
  exact_mod_cast c

theorem band_card (hr : 2 ≤ r) (j M : ℕ) : #(bandAt r j M) ≤ 60*(r+2)^2 := by
  by_cases h : (bandAt r j M).Nonempty
  · let v := (bandAt r j M).min' h
    have sub : bandAt r j M ⊆ Icc v (v+60*(r+2)^2-1) := by
      intro n p
      have q : v ∈ bandAt r j M := min'_mem _ h
      have d := band_diameter hr p q
      exact mem_Icc.mpr ⟨min'_le _ _ p,by omega⟩
    have w := card_le_card sub
    rw [Nat.card_Icc] at w
    have : 0 < 60*(r+2)^2 := by positivity
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
