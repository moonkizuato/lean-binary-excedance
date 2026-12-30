module
public import WordBases.FoldQuartetScale

/-! Choose equal outer gaps after adjusting for the one-row boundary weights. The remaining rounding cost is quartic in the weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def center (n : ℕ) (z : ℝ) := ⌊(mid n z-2*z+z^2)/z^2⌋₊

theorem center_bracket (h : Zone n z) :
    rate z (center n z) ≤ mid n z ∧ mid n z < rate z (center n z)+z^2 := by
  have p := pow_pos h.pos 2
  have q : 0 ≤ (mid n z-2*z+z^2)/z^2 :=
    div_nonneg (by linarith only [h.high,h.low,p]) p.le
  have a := (le_div_iff₀ p).mp (Nat.floor_le q)
  have b := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((mid n z-2*z+z^2)/z^2))
  unfold rate center
  constructor <;> linarith only [a,b]

theorem feasible (h : Zone n z) (l : rate z a ≤ mid n z)
    (u : mid n z < rate z a+z^2) :
    0 < a ∧ ∃ b : ℕ, 3 ≤ b ∧ n=a+b+a+1 := by
  have v := h.left
  unfold scaled at v
  unfold rate at l u
  have p : 0 < a := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero] at u
    linarith only [h.high,u,h.low]
  have t : 2*a+4 ≤ n := by
    by_contra! g
    have r : (n:ℝ) ≤ 2*a+3 := by exact_mod_cast (show n ≤ 2*a+3 by omega)
    linarith only [v,h.middle.2,h.pos,h.square,l,mul_le_mul_of_nonneg_right r (sq_nonneg z)]
  exact ⟨p,n-2*a-1,by omega,by omega⟩

theorem balanced_loss (z : ℝ) (e : n=a+b+a+1) :
    target n z-score z a b a =
      (mid n z-rate z a)^2*(mid n z+2*rate z a)+2*z^2*(mid n z-rate z a) := by
  have j := balance z e
  rw [balanced_score,target]
  rw [show (b:ℝ)*z^2=3*mid n z-2*rate z a by linarith only [j]]
  unfold rate
  ring

theorem rounded_loss (h : Zone n z) (e : n=a+b+a+1)
    (l : rate z a ≤ mid n z) (u : mid n z < rate z a+z^2) :
    target n z-score z a b a ≤ 11*z^4 := by
  have k : mid n z-rate z a ≤ z^2 := by linarith only [u]
  have p := pow_le_pow_left₀ (sub_nonneg.mpr l) k 2
  have g := mul_le_mul_of_nonneg_left (show mid n z+2*rate z a ≤ 9 by
    linarith only [h.bounded,l]) (sq_nonneg (mid n z-rate z a))
  rw [balanced_loss z e]
  linarith only [p,g,mul_le_mul_of_nonneg_left k (sq_nonneg z)]

theorem target_lower (h : Zone n z) :
    target n z-11*z^4 ≤ peak z n/z^2 := by
  obtain ⟨l,u⟩ := center_bracket h
  obtain ⟨a,b,v,e⟩ := feasible h l u
  have g := lower_score h.pos a (by omega : 0 < b) a e
  linarith only [g,rounded_loss h e l u]

theorem useful_lower (h : Zone n z) :
    mid n z^3 + 8*z^2 ≤ peak z n/z^2 := by
  have f := target_lower h
  rw [target] at f
  have g : 8 ≤ 4+2*mid n z-4*z-11*z^2 := by
    linarith only [h.middle.1,h.low,h.square]
  linarith only [f,mul_le_mul_of_nonneg_left g (sq_nonneg z)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
