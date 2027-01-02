module
public import WordBases.FoldMixtureRound

/-! Fixed corrections. The full interval of optimal corrections has radius 1/18 about the unit shift, and the optimum hit fraction is 40/93. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def success (z : ℝ) := window (27*z-27/2)

def fraction (f : ℕ → ℤ) (M : ℕ) := hits f 675000000 M/sampleSize M

theorem success_bound (z : ℝ) : success z ≤ 40/93 := optimal_bound _

theorem success_iff (z : ℝ) : success z=40/93 ↔ 17/18 ≤ z ∧ z ≤ 19/18 := by
  rw [success,optimal_endpoints]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]

theorem unit_shift : success 1=40/93 := (success_iff _).mpr (by norm_num)

theorem fixed_count (h : 675000001 ≤ M) (q : Near (fun _ => z) pred) :
    |hits pred 675000000 M-sampleSize M*success z| ≤ 812*(groupIndex M:ℝ) := by
  have a : 675000000 ≤ M := by omega
  have u := hits_upper (pred:=pred) a (prefix_error h)
    (by linarith : 27*z-27/2 ≤ 27*z-27/2+27) (by
      intro n hn _ g
      have v := abs_le.mp (hit_necessary q (by omega : 675000001 ≤ n) g)
      constructor <;> linarith only [v])
  have v := hits_lower (pred:=pred) (a:=27*z-27/2) (b:=27*z-27/2+27) a (prefix_error h) (by
    intro n hn _ g d
    apply hit_sufficient q (by omega : 675000001 ≤ n)
    rw [abs_lt]
    constructor <;> linarith only [g,d])
  rw [Nat.cast_ofNat] at u v
  rw [sampleSize,success,window,abs_le]
  constructor <;> linarith only [u,v]

theorem fraction_error (h : 1350000000 ≤ M) (q : Near (fun _ => z) pred) :
    (M:ℝ)*(fraction pred M-success z)^2 < 25600 := by
  have p : 675000001 ≤ M := by omega
  have g : 108*(groupIndex M:ℝ)^2+1 ≤ M := by
    have t := (group_range p).2.1
    unfold cycle at t
    exact_mod_cast t
  have a : (fraction pred M-success z)*sampleSize M =
      hits pred 675000000 M-sampleSize M*success z := by
    rw [sub_mul,fraction,div_mul_cancel₀ _ (sample_pos p).ne',mul_comm (success z)]
  have w := pow_le_pow_left₀ (abs_nonneg _) (fixed_count p q) 2
  rw [sq_abs,← a,mul_pow] at w
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) M) (sample_twice h) 2
  have t := mul_le_mul_of_nonneg_left b (sq_nonneg (fraction pred M-success z))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [g,w,t,sq_nonneg (groupIndex M:ℝ)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
