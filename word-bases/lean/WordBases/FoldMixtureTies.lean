module
public import WordBases.FoldMixtureGap

/-! Half-up and half-down rounding miss the infimum as soon as the first rising segment is complete. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def halfDown (f : ℕ → ℝ) (n : ℕ) : ℤ := ⌈trend n+f n-1/2⌉

def Fits (g : ℕ → ℤ) (M : ℕ) : Prop :=
  ∀ n : ℕ, 675000001 ≤ n → n ≤ M → g n=count3 n

theorem fits_tracks (q : Near dft pred) (p : Fits pred M) : Tracks dft M := by
  intro n h r
  have t := q n h
  rw [p n h r,Int.cast_natCast,abs_le] at t
  rw [targetShift,abs_le]
  constructor <;> linarith only [t]

theorem down_near (f : ℕ → ℝ) : Near f (halfDown f) := by
  intro n _
  have a : trend n+f n-1/2 ≤ (halfDown f n:ℝ) := Int.le_ceil _
  have b : (halfDown f n:ℝ) < trend n+f n-1/2+1 := Int.ceil_lt_add_one _
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem first_endpoints (h : 675000003 ≤ M) (p : Tracks dft M)
    (q : variation dft M ≤ variation follow M) :
    dft (beginCell 67500)=targetShift (beginCell 67500)+1/2 ∧
    dft (endBlock 67500)=targetShift (endBlock 67500)-1/2 := by
  have a := gap_cost h p
  rw [gap,start_number,turn_number] at a
  rw [start_number,turn_number]
  have u := abs_le.mp (p 675000001 le_rfl (by omega))
  have v := abs_le.mp (p 675000003 (by decide) h)
  constructor <;> linarith only [a,q,u,v]

theorem up_gap (h : 675000003 ≤ M) (p : Fits (rounded dft) M) :
    variation follow M < variation dft M := by
  by_contra! b
  have v := (first_endpoints h (fits_tracks (rounded_near _) p) b).1
  rw [start_number,targetShift] at v
  have a : trend 675000001+dft 675000001+1/2 < (rounded dft 675000001:ℝ)+1 :=
    Int.lt_floor_add_one _
  rw [p _ le_rfl (by omega),Int.cast_natCast] at a
  linarith only [v,a]

theorem down_gap (h : 675000003 ≤ M) (p : Fits (halfDown dft) M) :
    variation follow M < variation dft M := by
  by_contra! b
  have v := (first_endpoints h (fits_tracks (down_near _) p) b).2
  rw [turn_number,targetShift] at v
  have a : (halfDown dft 675000003:ℝ) < trend 675000003+dft 675000003-1/2+1 :=
    Int.ceil_lt_add_one _
  rw [p _ (by decide) h,Int.cast_natCast] at a
  linarith only [v,a]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
