module
public import WordBases.FoldFrequencyUniform

/-! The fluctuations at the lengths with a change form one arithmetic progression per cell. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def point (d j : ℕ) := d+3*(left d+j)

theorem point_eq (d j : ℕ) : point d j+2=turn d+3*j := by
  unfold point turn
  omega

theorem point_spec (p : 20001 ≤ k) (a : 1 ≤ j) (b : j ≤ size (k+1)) :
    startN ≤ point (k+1) j ∧ nominalWidth (point (k+1) j)=k ∧
    Block (k+1) (point (k+1) j) ∧ extra (point (k+1) j) (k+1)=j := by
  have g : 20002 ≤ k+1 := by omega
  have e := endpoints g
  have z := point_eq (k+1) j
  have u : Block (k+1) (point (k+1) j) := by
    unfold size at b
    exact (block_param g).mpr ⟨left (k+1)+j,by omega,by omega,rfl⟩
  have h := min_length g u
  have q := ((full_bounds g).2.2 u).2
  have f := cell_points p
  exact ⟨h,(cell_iff h p).mpr ⟨by omega,by omega⟩,u,by unfold extra point;omega⟩

theorem marked_step (p : 20001 ≤ k) (a : 1 ≤ j) (b : j ≤ size (k+1)) :
    delta (point (k+1) j)=dip k+33*j+32 := by
  obtain ⟨h,e,_,r⟩ := point_spec p a b
  have := point_eq (k+1) j
  have := at_base h e
  have := delta_add h
  omega

theorem size_bounds (p : 20002 ≤ d) :
    2*d ≤ 3*size d+3 ∧ 3*size d ≤ 2*d+1 ∧ 1 ≤ size d ∧ size d ≤ d := by
  have a := left_bounds p
  have b := right_bounds p
  have c := left_div p
  have e := right_div p
  have z := remainders d
  have f : loRem d+2 ≤ hiRem d+32 := by
    have h : ∀ i : Fin 48, loRem i.val+2 ≤ hiRem i.val+32 := by decide
    have s := h ⟨d%48,by omega⟩
    dsimp [loRem,hiRem] at s ⊢
    rw [Nat.mod_mod] at s
    exact s
  unfold size
  omega

theorem mark_ranks (p : 20001 ≤ k) (l : 0 ≤ x) (r : x ≤ 1)
    (a : 1 ≤ j) (b : j ≤ size (k+1)) :
    (below x (point (k+1) j) → (j:ℝ) ≤ x*size (k+1)+15) ∧
    (¬below x (point (k+1) j) → ((size (k+1)+1-j:ℕ):ℝ) ≤ (1-x)*size (k+1)+15) := by
  obtain ⟨h,e,_⟩ := point_spec p a b
  have := marked_step p a b
  have := limits p
  have := size_bounds (show 20002 ≤ k+1 by omega)
  exact rank_test (s := 33) (B := 15) (t := 11) h (congrArg (·+1) e) l r
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) b

theorem mark_error (p : 20001 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    error (fun j => below x (point (k+1) j)) x 0 (size (k+1)) ≤ 15 := by
  have g := sub_nonneg.mpr r
  apply combine
  · apply forward (by positivity)
    intro j a b
    rw [Nat.sub_zero,Nat.sub_zero]
    exact (mark_ranks p l r a b).1
  apply backward (by positivity)
  intro j a b
  rw [Nat.sub_zero]
  exact (mark_ranks p l r a b).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
