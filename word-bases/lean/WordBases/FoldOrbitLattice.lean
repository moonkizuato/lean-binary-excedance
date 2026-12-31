module
public import WordBases.FoldOrbitRefine

/-! Locating a real threshold between consecutive integer levels of a quadratic gives an exact integer comparison. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def residual (n b c : ℕ) (x : ℝ) := 27*x^2-b*x+c-16*n

theorem lattice {b c : ℕ} (p : (b:ℝ) < 27*x)
    (f : -1 < residual n b c x ∧ residual n b c x < 0) (d : ℕ) :
    x < (d:ℝ) ↔ b*d+16*n ≤ 27*d^2+c := by
  have v : 0 < 27*((d:ℝ)+x)-b := by linarith only [p,Nat.cast_nonneg (α:=ℝ) d]
  unfold residual at f
  constructor
  · intro k
    have l := mul_pos (sub_pos.mpr k) v
    by_contra! r
    have t : 27*(d:ℝ)^2+c+1 ≤ b*(d:ℝ)+16*n := by exact_mod_cast r
    linarith only [f.1,l,t]
  intro k
  have r : (b:ℝ)*d+16*n ≤ 27*(d:ℝ)^2+c := by exact_mod_cast k
  by_contra! t
  linarith only [f.2,r,mul_nonneg (sub_nonneg.mpr t) v.le]

theorem small_residue (p : 0 < x) (g : x ≤ 1/10000)
    (l : 0 ≤ u) (r : u ≤ 1) (e : |y-u*x| < 7*x^2) :
    |108*(1/x)*y+27*y^2-108*u| < 1/10 := by
  obtain ⟨a,b⟩ := abs_lt.mp e
  have d := mul_le_mul_of_nonneg_left g p.le
  have w : |y| ≤ 2*x := by
    rw [abs_le]
    constructor <;> linarith only [mul_nonneg l p.le,mul_le_mul_of_nonneg_right r p.le,
      d,a,b,p]
  have t := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs] at t
  have m := one_div_pos.mpr p
  have k : 1/x*x=1 := one_div_mul_cancel p.ne'
  have j : 1/x*x^2=x := by rw [sq,← mul_assoc,k,one_mul]
  have i : 1/x*(u*x)=u := by rw [mul_left_comm,k,mul_one]
  have z := mul_lt_mul_of_pos_left a m
  have s := mul_lt_mul_of_pos_left b m
  apply abs_lt.mpr
  constructor <;> linarith only [i,j,g,t,sq_nonneg y,z,s,d]

theorem shift_residue (h : startN ≤ n) {b c : ℕ} {m : ℝ} (g : (b:ℝ)=54*m)
    (v : 0 ≤ u) (t : u ≤ 1) (q : -9/10 ≤ 108*u+c-16-27*m^2)
    (w : 108*u+c-16-27*m^2 ≤ -1/10)
    (e : |y-u*nominal n| < 7*nominal n^2) :
    -1 < residual n b c (2/nominal n+m+y) ∧ residual n b c (2/nominal n+m+y) < 0 := by
  obtain ⟨l,r⟩ := abs_lt.mp (small_residue (nominal_small h).1 (nominal_small h).2 v t e)
  unfold residual
  rw [g,show (2:ℝ)/nominal n=2*(1/nominal n) by ring]
  constructor <;> linarith only [q,w,l,r,nominal_inverse h]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
