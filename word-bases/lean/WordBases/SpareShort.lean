module
public import WordBases.SpareLinks

/-! Quantitative estimates for chains of two to four links. The quadratic
and cubic costs have elementary powers-of-two majorants. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {w z r : ℕ}

theorem square_cost (u : ℕ) : 4*u^2 ≤ 5*2^u := by
  by_cases h : 3≤u
  · induction u, h using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [pow_succ (2:ℕ) u]
      nlinarith
  interval_cases u <;> decide

theorem cube_cost (u : ℕ) : u^3 ≤ 4*2^u := by
  by_cases h : 4≤u
  · induction u, h using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [pow_succ (2:ℕ) u]
      nlinarith [Nat.zero_le ((u-4)^3),show 4+(u-4)=u by omega,
        Nat.mul_le_mul_left (u*u) hu,Nat.mul_le_mul_left u hu]
  interval_cases u <;> decide

theorem pull (hu : 2≤u) (uv : u≤v) (vm : 2*v≤M) :
    M^2*2^(u-2) ≤ 5*link M u v*2^(v-2) := by
  have e : 2^v=2^(v-2)*4 := by
    rw [show 4=(2:ℕ)^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have c := square_cost v
  rw [e] at c
  have f : v^2 ≤ 5*2^(v-2) := by omega
  exact (link_trade (by omega) uv vm hu).trans
    ((Nat.mul_le_mul_left _ f).trans (le_of_eq (by ring)))

theorem two_links (hu : 2≤u) (uv : u≤v) (vw : v≤w) (wm : 2*w≤M) :
    4*M^2*2^(u-2) ≤ 5*link M u v*link M v w := by
  have c := link_trade (by omega) uv (show 2*v≤M by omega) hu
  have d := (square_cost v).trans (Nat.mul_le_mul_left 5 (link_pow (by omega) vw wm))
  calc
    _ = 4*(M^2*2^(u-2)) := by ring
    _ ≤ 4*(link M u v*v^2) := Nat.mul_le_mul_left _ c
    _ = link M u v*(4*v^2) := by ring
    _ ≤ link M u v*(5*link M v w) := Nat.mul_le_mul_left _ d
    _ = _ := by ring

theorem three_links (hu : 2≤u) (uv : u≤v) (vw : v≤w) (wz : w≤z) (zm : 2*z≤M) :
    4*M^4 ≤ 25*(link M u v*link M v w*link M w z) := by
  have d := two_links (show 2≤v by omega) vw wz zm
  have c := pull hu uv (show 2*v≤M by omega)
  have e : M^2 ≤ 5*link M u v*2^(v-2) := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans c
  calc
    _ = 4*M^2*M^2 := by ring
    _ ≤ 4*M^2*(5*link M u v*2^(v-2)) := Nat.mul_le_mul_left _ e
    _ = 5*link M u v*(4*M^2*2^(v-2)) := by ring
    _ ≤ 5*link M u v*(5*link M v w*link M w z) := Nat.mul_le_mul_left _ d
    _ = _ := by ring

theorem cube_pull (hw : 3≤w) (wz : w≤z) (zr : z≤r) (rm : 2*r≤M) :
    M^3*2^(w-2) ≤ 8*(link M w z*link M z r) := by
  have h := link_trade (by omega) wz (show 2*z≤M by omega) hw
  have e := (cube_cost z).trans (Nat.mul_le_mul_left 4 (link_pow (by omega) zr rm))
  rw [show w-2=w-3+1 by omega,pow_succ (2:ℕ) (w-3),← mul_assoc]
  exact (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ e))).trans (le_of_eq (by ring))

theorem four_links (hu : 2≤u) (uv : u≤v) (vw : v≤w) (hw : 3≤w) (wz : w≤z)
    (zr : z≤r) (rm : 2*r≤M) :
    M^7 ≤ 200*(link M u v*link M v w*link M w z*link M z r) := by
  have c := pull hu uv (show 2*v≤M by omega)
  have e : M^2 ≤ 5*link M u v*2^(v-2) := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans c
  have b := pull (show 2≤v by omega) vw (show 2*w≤M by omega)
  have t := cube_pull hw wz zr rm
  calc
    _ = M^3*M^2*M^2 := by ring
    _ ≤ M^3*M^2*(5*link M u v*2^(v-2)) := Nat.mul_le_mul_left _ e
    _ = M^3*5*link M u v*(M^2*2^(v-2)) := by ring
    _ ≤ M^3*5*link M u v*(5*link M v w*2^(w-2)) := Nat.mul_le_mul_left _ b
    _ = 25*link M u v*link M v w*(M^3*2^(w-2)) := by ring
    _ ≤ 25*link M u v*link M v w*(8*(link M w z*link M z r)) := Nat.mul_le_mul_left _ t
    _ = _ := by ring

end WordBases.Pieces.WindowPoly.Spare
