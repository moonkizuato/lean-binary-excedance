module
public import WordBases.ThinFull

/-! When the full rows have at most one zero, the lighter row
is automatically short. No length bound is imposed on that row. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Thin
variable {n h k : ℕ} {x y z : Row}

def light (n : ℕ) := opposite (lead (wt n+1) n)

theorem light_zero (n : ℕ) : light (2*n)=gap (wt n+1) (light n) := by
  simp only [light,wt_even,lead_zero _ (Nat.succ_pos _),opposite,gap]
  simp only [mul_neg,neg_add]

theorem light_one (n : ℕ) : light (2*n+1)=light n := by
  unfold light
  rw [wt_odd,lead_one (by omega : wt n≤wt n+1)]

private theorem large_tri (g : 3≤k) : (k:ℤ)≤tri k := by
  have u := twice k
  linarith only [u,mul_nonneg (Int.natCast_nonneg k) (show 0≤(k:ℤ)-3 by omega)]

structure LightBounds (x : Row) : Prop where
  first : x.1=0
  mid : 1≤x.2.1
  steep : x.2.1≤x.2.2+1

theorem steep_step (b : LightBounds x) (hi : 3≤k) :
    (gap k x).2.1 ≤ (gap k x).2.2 ∧ 3≤(gap k x).2.1 := by
  obtain ⟨z,m,l⟩ := b
  simp only [gap,z,mul_zero,zero_add]
  constructor
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (large_tri hi) (by omega))
      (mul_nonneg (by omega) (by omega))
  exact (show (3:ℤ)≤k by omega).trans (le_mul_of_one_le_right (by omega) m)

theorem light_bounds (n : ℕ) : LightBounds (light n) ∧
    (n:ℤ)<(2:ℤ)^(wt n)*(light n).2.1 := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨⟨rfl,by decide,by decide⟩,by decide⟩
  | bit b n ih =>
    obtain ⟨a,w⟩ := ih
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,pow_succ,light_one]
      refine ⟨a,?_⟩
      change ((2*n+1:ℕ):ℤ)<_
      push_cast
      linarith only [w]
    | false =>
      by_cases e : n=0
      · subst n; exact ⟨a,w⟩
      have h := wt_positive e
      have two : (2:ℤ)≤(wt n:ℤ)+1 := by omega
      have t : 2*(light n).2.1≤(gap (wt n+1) (light n)).2.1 := by
        simp only [gap,a.first,mul_zero,zero_add,Nat.cast_add,Nat.cast_one]
        exact mul_le_mul_of_nonneg_right two (by have := a.mid; omega)
      rw [Nat.bit_false,wt_even,light_zero]
      constructor
      · have one := a.mid
        refine ⟨by simp [gap,a.first],by omega,?_⟩
        by_cases small : wt n+1=2
        · have l := a.steep
          rw [small]
          norm_num [gap,tri,a.first]
          omega
        have u := (steep_step a (show 3≤wt n+1 by omega)).1
        omega
      change ((2*n:ℕ):ℤ)<_
      push_cast
      linarith only [w,mul_le_mul_of_nonneg_left t (show 0≤(2:ℤ)^(wt n) by positivity)]

private theorem narrow (b : LightBounds x) (sy : Small y) (sz : Small z)
    (d : det x y z=1 ∨ det x y z= -1) :
    x.2.1 ≤ 4 ∧ (x.2.2<x.2.1 ∨ x.2.1<3) := by
  obtain ⟨zero,mid,steep⟩ := b
  rcases sy with rfl|rfl|rfl <;> rcases sz with rfl|rfl|rfl <;>
    norm_num [det,zero] at d <;> omega

theorem lighter (sy : Small y) (sz : Small z)
    (d : det (light n) y z=1 ∨ det (light n) y z= -1) :
    n<2^(wt n+2) ∧ (2≤wt n → n%2=1) := by
  obtain ⟨b,c⟩ := light_bounds n
  obtain ⟨u,t⟩ := narrow b sy sz d
  constructor
  · have v := c.trans_le (mul_le_mul_of_nonneg_left u (by positivity))
    rw [pow_add]
    exact_mod_cast v
  intro hi
  by_contra bad
  have e : n=2*(n/2) := by omega
  have w := hi
  rw [e,wt_even] at w
  have hh := steep_step (light_bounds (n/2)).1 (show 3≤wt (n/2)+1 by omega)
  rw [e,light_zero] at t
  omega

end Thin

end WordBases.Window.Head
