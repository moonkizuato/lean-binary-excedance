module
public import WordBases.FoldShiftedLocation

/-! The displaced comparison for the exceptional endpoint. The linear coefficient also has the form four plus four over the square root of three. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def initial : ℝ := (8+2*junction 1)/3

theorem initial_bounds : 6 < initial ∧ initial < 7 := by
  unfold initial
  constructor <;> linarith [small_junction.1,small_junction.2]

theorem initial_value : initial = 4+4/root 2 3 := by
  obtain ⟨p,e⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ)<3)
  rw [initial,junction_one]
  field_simp
  linarith only [e]

theorem endpoint_tie (s : Switch n 1 z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    splitValue z n = 2+scaled n z := by
  have a : 2 ≤ n := by omega
  obtain ⟨ls,g,f,d⟩ := s.left
  obtain ⟨v,j,w,e⟩ := s.right
  have h := (SparseEnds.sparse s.pos a g d.le).1
  have t := (peak_spec s.pos n).2.1 _ (SparseEnds.ends_length a)
  rw [f] at h
  rw [← (triple_exact s.pos low hn j e w).2,le_antisymm h t,ends_mass z a,
    mul_div_cancel_left₀ _ (pow_pos s.pos 2).ne']
  rfl

def balanceDefect (x z : ℝ) := (x+4*z-2*z^2)^2-4*(2+x)

theorem initial_identity_shifted (x z : ℝ) :
    (x+initial*z-junction 1)*(x+junction 1-4+(8-initial)*z) =
      balanceDefect x z+(4*x-16/3+16*z-4*z^2)*z^2 := by
  have f : junction 1^2=4*junction 1+8 := by
    rw [junction_one]
    obtain ⟨_,e⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ)<3)
    linarith only [e]
  unfold balanceDefect initial
  linarith only [f,congrArg (fun x => x*z) f,congrArg (fun x => x*z^2) f]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
