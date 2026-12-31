module
public import WordBases.FoldFrequencyNeighbor

/-! Every cell contains a consecutive unmarked and marked pair near each target in the limiting interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem raw_approx (p : 20001 ≤ k) (l : 0 ≤ x) (r : x ≤ 1)
    (e : point (k+1) (choose x (k+1))=n) :
    (35+22*x)*((k+1:ℕ):ℝ) ≤ (delta n:ℝ)+108 ∧
    (delta n:ℝ) ≤ (35+22*x)*((k+1:ℕ):ℝ)+299 := by
  have f : 20002 ≤ k+1 := by omega
  obtain ⟨a,b,_⟩ := choose_bounds f l r
  obtain ⟨s,t⟩ := choose_approx f l r
  obtain ⟨u,v,_⟩ := limits p
  have h := marked_step p a b
  rw [e] at h
  have m : 35*((k+1:ℕ):ℝ)+33*(choose x (k+1):ℝ) ≤ (delta n:ℝ)+42 := by
    exact_mod_cast (show 35*(k+1)+33*choose x (k+1) ≤ delta n+42 by omega)
  have q : (delta n:ℝ) ≤ 35*((k+1:ℕ):ℝ)+33*(choose x (k+1):ℝ)+255 := by
    exact_mod_cast (show delta n ≤ 35*(k+1)+33*choose x (k+1)+255 by omega)
  constructor <;> linarith only [s,t,m,q]

theorem transfer (h : startN ≤ m) (e : nominalWidth m=k)
    (l : 0 ≤ x) (r : x ≤ 1)
    (a : (35+22*x)*((k+1:ℕ):ℝ) ≤ (delta m:ℝ)+173)
    (b : (delta m:ℝ) ≤ (35+22*x)*((k+1:ℕ):ℝ)+299) :
    |normalized m-(35+22*x)| ≤ 470/radius m := by
  have q := (radius_spec h).1
  obtain ⟨u,v⟩ := radius_bounds h (congrArg (·+1) e)
  have t : 0 < 35+22*x := by linarith only [l]
  have i := mul_lt_mul_of_pos_left u t
  have j := mul_lt_mul_of_pos_left v t
  unfold normalized
  rw [div_sub' q.ne',abs_div,abs_of_pos q,div_le_div_iff_of_pos_right q,abs_le]
  constructor <;> linarith only [a,b,i,j,r]

theorem fill_cell (p : 20001 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    ∃ n : ℕ, startN ≤ n ∧ nominalWidth n=k ∧ nominalWidth (n+1)=k ∧
      (early n).ncard=0 ∧ (early (n+1)).ncard=1 ∧
      |normalized n-(35+22*x)| ≤ 470/radius n ∧
      |normalized (n+1)-(35+22*x)| ≤ 470/radius (n+1) := by
  have f : 20002 ≤ k+1 := by omega
  obtain ⟨a,b,_⟩ := choose_bounds f l r
  let m := point (k+1) (choose x (k+1))
  obtain ⟨h,e,t,_⟩ := point_spec p a b
  obtain ⟨g,v,s,u⟩ := before_point p a b
  have z : m-1+1=m := by unfold m;have := large h;omega
  refine ⟨m-1,?_⟩
  rw [z]
  refine ⟨g,v,e,s,(block_rule h).mpr ⟨_,t⟩,?_⟩
  obtain ⟨l₁,l₂⟩ := raw_approx p l r (rfl : point (k+1) (choose x (k+1))=m)
  have w : (delta (m-1):ℝ)+65=delta m := by exact_mod_cast u
  exact ⟨transfer g v l r (by linarith only [l₁,w]) (by linarith only [l₂,w]),
    transfer h e l r (by linarith only [l₁]) l₂⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
