module
public import WordBases.FoldDiluteSupports

/-! The degree is at most twice the number of occupied sites. Comparing at half weight controls the deficit from that degree. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

theorem occupied_zip (a b : List ℕ) (e : a.length=b.length) :
    occupied a+occupied b ≤ 2*occupied (List.zipWith (·+·) a b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [occupied]
  | cons x a ih =>
    cases b with
    | nil => simp at e
    | cons y b =>
      have h := ih b (by simpa using e)
      simp only [List.zipWith_cons_cons,occupied]
      split_ifs <;> omega

theorem degree {p : Tiles × Tiles} (h : p ∈ fiber ls) :
    p.1.length+p.2.length ≤ 2*occupied ls := by
  obtain ⟨⟨a,b⟩,q,rfl⟩ := mem_image.mp h
  obtain ⟨u,v,_,_,e⟩ := (mem_choices ..).mp q
  simp only [materialize,tile_length]
  have r := occupied_zip a b (u.trans v.symm)
  rw [e] at r
  exact r

theorem monomial_cost (hx : 0 ≤ x) (a : x ≤ 1) (d : ℕ) :
    2-x ≤ x^d+(1-x)*(2:ℝ)^d := by
  have p := one_add_mul_le_pow (a:=x-1) (by linarith) d
  rw [show 1+(x-1)=x by ring] at p
  have q := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) d
  rw [show (1:ℝ)+1=2 by norm_num] at q
  linarith only [p,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr a)]

theorem homogeneous_cost (hx : 0 < x) (a : x ≤ 1) (hy : 0 < y) (e : k ≤ d) :
    (2-x)*(x*y)^k ≤ x^d*y^k+(1-x)*2^d*(x*y/2)^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' e
  rw [pow_add,pow_add,div_pow]
  have h := mul_le_mul_of_nonneg_right (monomial_cost hx.le a r) (pow_nonneg (mul_pos hx hy).le k)
  refine h.trans_eq ?_
  rw [mul_pow]
  field_simp

theorem half_comparison (hx : 0 < x) (a : x ≤ 1) (hy : 0 < y) (ls : List ℕ) :
    (2-x)*mass (x*y) ls ≤ x^(2*occupied ls)*mass y ls +
      (1-x)*2^(2*occupied ls)*mass (x*y/2) ls := by
  simp only [mass,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun _ hp => homogeneous_cost hx a hy (degree hp))

theorem degree_upper (hx : 0 < x) (a : x ≤ 1) (hy : 0 < y)
    (e : 2*occupied ls ≤ d) : x^d*mass y ls ≤ mass (x*y) ls := by
  rw [mass,mass,mul_sum]
  refine sum_le_sum (fun p hp => ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le a ((degree hp).trans e))
    (pow_nonneg hy.le _)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
