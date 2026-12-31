module
public import WordBases.FoldOrbitCoordinate

/-! An elementary denominator descent for a square root strictly between consecutive integers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem square_gap {d m : ℤ} (s : x^2=(d:ℝ)) (l : (m:ℝ) < x)
    (r : x < (m:ℝ)+1) (q : ℚ) : x ≠ (q:ℝ) := by
  classical
  intro e
  let admissible := fun n : ℕ => 0 < n ∧ ∃ b : ℤ, (n:ℝ)*x=(b:ℝ)
  have seed : ∃ n, admissible n := by
    refine ⟨q.den,q.den_pos,q.num,?_⟩
    rw [e,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]
  let n := Nat.find seed
  obtain ⟨h,b,f⟩ := Nat.find_spec seed
  have p : (0:ℝ) < n := by exact_mod_cast h
  change (n:ℝ)*x=(b:ℝ) at f
  let k := b-(n:ℤ)*m
  have g : (k:ℝ)=(n:ℝ)*(x-m) := by
    unfold k
    push_cast
    linarith only [f]
  have a : (0:ℝ) < k := by rw [g];exact mul_pos p (sub_pos.mpr l)
  have t : (k:ℝ) < n := by
    rw [g]
    linarith only [mul_lt_mul_of_pos_left r p]
  have j : (0:ℤ) < k := by exact_mod_cast a
  have v : (k.toNat:ℝ)=(k:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg j.le]
  have u : k.toNat < n := by
    exact_mod_cast (show (k.toNat:ℝ) < n by rw [v];exact t)
  apply Nat.find_min seed u
  refine ⟨by exact_mod_cast (show (0:ℝ) < k.toNat by rw [v];exact a),
    (n:ℤ)*d-b*m,?_⟩
  rw [v,g]
  push_cast
  linarith only [congrArg (fun t : ℝ => t*(m:ℝ)) f,congrArg (fun t : ℝ => (n:ℝ)*t) s]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
