module
public import WordBases.FoldFrequencyEnvelope

/-! The exact decreasing segment and the three interlaced increasing segments. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def extra (n d : ℕ) := (n-d)/3-left d

theorem extra_left (q : n ≤ turn d) : extra n d=0 := by
  unfold turn at q
  unfold extra
  omega

theorem extra_right (q : turn d ≤ n) :
    n-turn d ≤ 3*extra n d ∧ 3*extra n d ≤ n-turn d+2 := by
  unfold turn extra at *
  omega

theorem extra_peak (d : ℕ) :
    extra (last d) d=size d := by
  unfold last extra size
  omega

theorem at_base (h : startN ≤ n) (e : nominalWidth n=k) :
    81*count n+10801080027=dip k+16*turn (k+1)+81*extra n (k+1) := by
  have t := dip_id (show 20001 ≤ k by rw [← e];exact width_min h)
  have := count_formula h e
  unfold extra
  omega

theorem delta_add (h : startN ≤ n) :
    delta n+16*n=81*count n+10801080027 := by
  have g := at_base h rfl
  unfold delta
  apply Nat.sub_add_cancel
  rcases le_total n (turn (nominalWidth n+1)) with a|a
  · omega
  have := extra_right a
  omega

theorem falling (h : startN ≤ n) (e : nominalWidth n=k) (p : n ≤ turn (k+1)) :
    delta n=dip k+16*(turn (k+1)-n) := by
  have := at_base h e
  have := delta_add h
  have := extra_left p
  omega

theorem rising (h : startN ≤ n) (e : nominalWidth n=k) (p : turn (k+1) ≤ n) :
    delta n=dip k+11*(n-turn (k+1))+27*(3*extra n (k+1)-(n-turn (k+1))) ∧
    dip k+11*(n-turn (k+1)) ≤ delta n ∧
    delta n ≤ dip k+11*(n-turn (k+1))+54 := by
  have := at_base h e
  have := delta_add h
  have := extra_right p
  omega

theorem peak_gap (h : startN ≤ n) (e : nominalWidth n=k) (p : n ≤ last (k+1)) :
    delta n+11*(last (k+1)-n) ≤ peak k ∨ n < turn (k+1) := by
  have f : 20001 ≤ k := by rw [← e];exact width_min h
  have b := at_base h e
  have a := delta_add h
  have t := extremal_step f
  have y : 3*(size (k+1)-extra n (k+1)) ≥ last (k+1)-n ∨ n < turn (k+1) := by
    unfold extra size last turn at *
    omega
  have l : extra n (k+1) ≤ size (k+1) := by
    unfold extra size last at *
    omega
  omega

theorem overshoot (h : startN ≤ n) (e : nominalWidth n=k) (p : last (k+1) ≤ n) :
    delta n+16*(n-last (k+1))=peak k := by
  have f : 20001 ≤ k := by rw [← e];exact width_min h
  have b := at_base h e
  have a := delta_add h
  have t := extremal_step f
  have y : extra n (k+1)=size (k+1) := by
    have r := ((cell_iff h f).mp e).2
    have := (cell_points f).2.2.2.1
    unfold extra size last at *
    omega
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
