module
public import WordBases.FoldMixtureAffine

/-! A perfect fit is a correction in each closed unit interval about the exact residual. The running projection uses the upper endpoint at the first length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def targetShift (n : ℕ) := (count3 n:ℝ)-trend n

def Tracks (f : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ n : ℕ, 675000001 ≤ n → n ≤ M → |f n-targetShift n| ≤ 1/2

theorem tracks_iff (f : ℕ → ℝ) :
    (∀ M : ℕ, Tracks f M) ↔ Near f (fun n => (count3 n:ℤ)) := by
  have e (n : ℕ) : |(↑(↑(count3 n):ℤ):ℝ)-(trend n+f n)| = |f n-targetShift n| := by
    rw [Int.cast_natCast,abs_sub_comm (f n),targetShift]
    congr 1
    ring
  constructor
  · intro q n h
    rw [e]
    exact q n n h le_rfl
  intro q M n h _
  rw [← e]
  exact q n h

theorem tracks_mono (q : Tracks dft j) (h : i ≤ j) : Tracks dft i :=
  fun n p r => q n p (r.trans h)

def project (y x : ℝ) := max (y-1/2) (min (y+1/2) x)

theorem project_mem (y x : ℝ) : |project y x-y| ≤ 1/2 := by
  have l : y-1/2 ≤ project y x := le_max_left ..
  have r : project y x ≤ y+1/2 := max_le (by linarith) (min_le_left ..)
  rw [abs_le]
  constructor <;> linarith only [l,r]

def follow : ℕ → ℝ
  | 0 => 0
  | n+1 => if n < 675000001 then targetShift (n+1)+1/2 else project (targetShift (n+1)) (follow n)

theorem first_follow : follow 675000001=targetShift 675000001+1/2 := by
  rw [follow,ite_eq_left (by decide)]

theorem follow_next (h : 675000001 ≤ n) :
    follow (n+1)=project (targetShift (n+1)) (follow n) := by
  rw [follow,ite_eq_right h.not_gt]

theorem follow_tracks (M : ℕ) : Tracks follow M := by
  intro n h _
  rcases eq_or_lt_of_le h with e|e
  · rw [← e,first_follow,add_sub_cancel_left]
    norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [follow_next (by omega)]
  exact project_mem ..

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
