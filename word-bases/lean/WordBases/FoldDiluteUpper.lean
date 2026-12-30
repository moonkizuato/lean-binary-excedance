module
public import WordBases.FoldDiluteFlow

/-! An upper estimate uniform in the number of occupied sites. Only the two-site case has an extra main term. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds Moment

def scaled (n : ℕ) (z : ℝ) := ((n:ℝ)-1)*z^2

def cost (B : ℕ) := 2*(ceiling B^2+ceiling B+6)

theorem cost_pos (B : ℕ) : 0 < cost B := by
  have := ceiling_pos B
  unfold cost
  positivity

theorem scaled_nonneg (hn : 1 ≤ n) (z : ℝ) : 0 ≤ scaled n z := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)

theorem below_scaled (z : ℝ) (n i : ℕ) :
    SparseEnds.distance z n i ≤ scaled n z := by
  unfold SparseEnds.distance scaled
  exact mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)

theorem support_bound (h : Regime B n z) (g : ls.length=n)
    (e : occupied ls=r+1) (hr : 2 ≤ r) :
    mass z ls ≤ z^2*(term (scaled n z) r+cost B*z) := by
  obtain ⟨i,w,l,hw,f,rfl⟩ := extract e
  simp only [List.length_append,List.length_replicate,List.length_cons] at g
  have hn : i < n := by omega
  have hz := h.pos
  have c := estimate h (show i+1+l.length=n by omega)
  have d := c.main i (by omega) (0+0+w)
  have p := row_step hz hw (single_nn B hz _) c.row 0 0
  rw [f] at d p
  have q : single B z r = (ceiling B+6)*z^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [single]
  rw [q] at p
  rw [mass_flow,zeros,zero_add]
  have a := term_le (distance_nonneg z hn) (below_scaled z n i) r
  have b := mul_le_mul_of_nonneg_left (h.capped hn)
    (show 0 ≤ 2*z*ceiling B from mul_nonneg (by positivity) (ceiling_pos B).le)
  refine p.trans ?_
  have o := d.trans (add_le_add a b)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left o (sq_nonneg z)]

theorem two_site_bound (h : Regime B n z) (hn : 2 ≤ n)
    (g : ls.length=n) (e : occupied ls ≤ 2) :
    mass z ls ≤ z^2*(2+scaled n z) := by
  have t := (sparse h.pos hn g e).1
  rw [ends_mass z hn] at t
  exact t

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
