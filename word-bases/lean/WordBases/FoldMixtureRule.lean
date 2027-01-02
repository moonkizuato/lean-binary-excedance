module
public import WordBases.FoldMixtureTies

/-! A tie rule on the nonnegative half-integers. True denotes rounding down. A positive period is imposed on the lower of the two eligible integers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def chosen (rule : ℕ → Bool) (f : ℕ → ℝ) (n : ℕ) : ℤ :=
  if rule ⌊trend n+f n⌋₊ then halfDown f n else rounded f n

def periodic (p : ℕ) (table : ℕ → Bool) (k : ℕ) := table (k%p)

theorem chosen_near (rule : ℕ → Bool) (f : ℕ → ℝ) : Near f (chosen rule f) := by
  intro n h
  rw [chosen]
  split
  · exact down_near f n h
  exact rounded_near f n h

theorem chosen_at (rule : ℕ → Bool) (e : trend n+dft n=(k:ℝ)+1/2) :
    chosen rule dft n=if rule k then (k:ℤ) else (k:ℤ)+1 := by
  have a : ⌊trend n+dft n⌋₊=k := by
    rw [e,Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [chosen,a,halfDown,rounded,e,add_sub_cancel_right,Int.ceil_natCast,
    show (k:ℝ)+1/2+1/2=(↑(k+1:ℕ):ℝ) by push_cast;ring,Int.floor_natCast]
  simp

theorem upper_iff (rule : ℕ → Bool) (e : dft n=targetShift n+1/2) :
    chosen rule dft n=count3 n ↔ rule (count3 n)=true := by
  unfold targetShift at e
  rw [chosen_at rule (by linarith only [e] : trend n+dft n=(count3 n:ℝ)+1/2)]
  split <;> simp_all

theorem lower_iff (rule : ℕ → Bool) (e : dft n=targetShift n-1/2)
    (u : count3 n=k+1) :
    chosen rule dft n=count3 n ↔ rule k=false := by
  unfold targetShift at e
  rw [u,Nat.cast_succ] at e
  rw [chosen_at rule (by linarith only [e] : trend n+dft n=(k:ℝ)+1/2),u,Nat.cast_succ]
  split <;> simp_all

theorem apply_rule (rule : ℕ → Bool) (h : 675000001 ≤ n)
    (a : follow n=targetShift n+1/2 → rule (count3 n)=true)
    (b : follow n=targetShift n-1/2 → ∃ k : ℕ, count3 n=k+1 ∧ rule k=false) :
    chosen rule follow n=count3 n := by
  have q := abs_le.mp (follow_tracks n n h le_rfl)
  rcases eq_or_lt_of_le q.2 with e|e
  · have t : follow n=targetShift n+1/2 := by linarith only [e]
    exact (upper_iff rule t).mpr (a t)
  rcases eq_or_lt_of_le q.1 with d|d
  · have t : follow n=targetShift n-1/2 := by linarith only [d]
    obtain ⟨k,p,r⟩ := b t
    exact (lower_iff rule t p).mpr r
  exact strict_hits h (abs_lt.mpr ⟨d,e⟩) (chosen_near _ _)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
