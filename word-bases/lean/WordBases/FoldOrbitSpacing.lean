module
public import WordBases.FoldOrbitVisits

/-! Counts and reciprocal displacements. The bound on the total spacing error is independent of the number of intervening steps. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def span (x y : ℝ) := 2/3*(1/x-1/y)

theorem drift (p : Zone n x) (q : Zone n y) (e : x < y) :
    0 < span x y-(cut n y-cut n x) ∧
    span x y-(cut n y-cut n x) < 1/10000 := by
  constructor
  · exact sub_pos.mpr (cut_change p q e).2
  unfold cut axis span
  rw [show (2:ℝ)/x=2*(1/x) by ring,show (2:ℝ)/y=2*(1/y) by ring]
  linarith only [(offset_bounds p).1,(offset_bounds q).2]

theorem total_spacing (p : Zone n x) (q : Zone n y) (e : x < y)
    (i : cut n x=(a:ℝ)) (j : cut n y=(b:ℝ)) :
    0 < 1/x-1/y-3/2*((b:ℝ)-a) ∧ 1/x-1/y-3/2*((b:ℝ)-a) < 3/20000 := by
  obtain ⟨l,r⟩ := drift p q e
  unfold span at *
  constructor <;> linarith only [l,r,i,j]

theorem count_error (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    span x y-10001/10000 < ((changes n x y).ncard:ℝ) ∧
    ((changes n x y).ncard:ℝ) < span x y+1 := by
  have u : ⌊cut n x⌋₊ < ⌈cut n y⌉₊ := (Nat.lt_ceil).mpr
    ((Nat.floor_le (cut_pos p).le).trans_lt (cut_strict p q e))
  have k : 1 ≤ ⌈cut n y⌉₊-⌊cut n x⌋₊ := by omega
  rw [change_count p q g e,Nat.cast_sub k,Nat.cast_sub u.le,Nat.cast_one]
  constructor
  · linarith only [(drift p q e).2,Nat.floor_le (cut_pos p).le,Nat.le_ceil (cut n y)]
  linarith only [(drift p q e).1,Nat.lt_floor_add_one (cut n x),
    Nat.ceil_lt_add_one (cut_pos q).le]

theorem steps (p : Zone n x) (q : Zone n y) (e : x < y)
    (k : Pick n x a) (l : Pick n y b) : a ≤ b := by
  by_contra! h
  have f : (b:ℝ)+1 ≤ a := by exact_mod_cast h
  linarith only [l.1,k.2,cut_strict p q e,f]

theorem adjacent_switches (p : Zone n x) (q : Zone n y) (e : x < y)
    (g : Only n x 3) (i : cut n x=(a:ℝ)) (j : cut n y=((a+1:ℕ):ℝ)) :
    3/2 < 1/x-1/y ∧ 1/x-1/y < 3/2+3/20000 ∧
      ∀ z : ℝ, x < z → z < y → ∀ ls, Best n z ls ↔ ls=option n (a+1) := by
  obtain ⟨l,r⟩ := total_spacing p q e i j
  push_cast at l r
  refine ⟨by linarith only [l],by linarith only [r],?_⟩
  intro z u v ls
  have h := between p q u.le v.le
  apply one h (after p h (g.wins p.pos) u)
  · exact (cut_strict h q v).trans_eq j
  rw [Nat.cast_add,Nat.cast_one,← i]
  exact add_lt_add_left (cut_strict p h u) 1

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
