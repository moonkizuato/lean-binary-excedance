module
public import WordBases.FoldDilutePassage

/-! Any prescribed finite initial segment occurs at every sufficiently large length. Each open interval has an exact support count. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment
open scoped Classical

def threshold (n r : ℕ) : ℝ :=
  if h : ∃ z : ℝ, Switch n r z then h.choose else 0

theorem Switch.value (a : Switch n r z) : threshold n r=z := by
  have h : ∃ w, Switch n r w := ⟨z,a⟩
  rw [threshold,dite_eq_left h]
  exact a.unique h.choose_spec.pos h.choose_spec.left h.choose_spec.right

theorem threshold_limit (hr : 0 < r) (hu : 0 < u) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Switch n r (threshold n r) ∧ |((n:ℝ)-1)*threshold n r^2-junction r| < u := by
  obtain ⟨N,h,f⟩ := passage hr hu
  refine ⟨N,h,fun n g => ?_⟩
  obtain ⟨z,t,w⟩ := f n g
  rw [t.value]
  exact ⟨t,w⟩

def Segment (n k : ℕ) : Prop :=
  2 ≤ n ∧ ∀ r : ℕ, 0 < r → r ≤ k → Switch n r (threshold n r)

theorem finite_segment (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Segment n k := by
  induction k with
  | zero => exact ⟨2,fun _ h => ⟨h,fun _ g e => (g.not_ge e).elim⟩⟩
  | succ k ih =>
    obtain ⟨N,f⟩ := ih
    obtain ⟨M,_,g⟩ := threshold_limit (by omega : 0 < k+1) zero_lt_one
    refine ⟨max N M,fun n e => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp e
    refine ⟨(f n a).1,fun r p q => ?_⟩
    rcases Nat.le_succ_iff.mp q with t|t
    · exact (f n a).2 r p t
    subst r
    exact (g n b).1

theorem Segment.ordered (h : Segment n k) (p : 0 < i) (e : i < j) (q : j ≤ k) :
    threshold n i < threshold n j :=
  (h.2 i p (by omega)).next (h.2 j (by omega) q) e

theorem Segment.between (h : Segment n k) (hr : 0 < r) (t : r ≤ k)
    (hz : 0 < z) (l : r=1 ∨ threshold n (r-1)<z) (u : z < threshold n r) :
    Only n z r := by
  intro ls g p
  have a := (h.2 r hr t).before z hz u ls g p
  by_cases f : r=1
  · have := winner_min hz h.1 g p
    omega
  have b := (h.2 (r-1) (by omega) (by omega)).after z (l.resolve_left f) ls g p
  omega

theorem Segment.interval_iff (h : Segment n k) (hr : 0 < r) (t : r ≤ k) (hz : 0 < z) :
    Wins n z r ↔ (r=1 ∨ threshold n (r-1) ≤ z) ∧ z ≤ threshold n r := by
  have a := h.2 r hr t
  constructor
  · rintro ⟨ls,g,p,c⟩
    refine ⟨?_,le_of_not_gt (fun e => ?_)⟩
    · by_cases f : r=1
      · exact Or.inl f
      right
      by_contra! q
      have := (h.2 (r-1) (by omega) (by omega)).before z hz q _ g p
      omega
    have := a.after z e _ g p
    omega
  rintro ⟨l,u⟩
  rcases lt_or_eq_of_le u with v|v
  · by_cases g : r=1
    · exact (h.between hr t hz (Or.inl g) v).wins hz
    rcases lt_or_eq_of_le (l.resolve_left g) with b|b
    · exact (h.between hr t hz (Or.inr b) v).wins hz
    rw [← b]
    have f := (h.2 (r-1) (by omega) (by omega)).right
    rw [Nat.sub_add_cancel hr] at f
    exact f
  rw [v]
  exact a.left

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
