module
public import WordBases.ThinStep

/-! Allow the third row to have arbitrary length even when
all weights agree. A last zero at height at least three is impossible. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Thin
variable {h : ℕ} {x y z : Row}

private theorem large_last (hi : 3≤h) (v : Fixed x) :
    let r := gap h x
    2≤r.2.2 ∧ 2≤3*r.2.2-r.2.1 ∧ 2≤r.1-2*r.2.1+3*r.2.2 := by
  have a := v.bounds.first
  have b := v.bounds.middle
  have c := v.bounds.last
  have lo : (3:ℤ)≤h := by omega
  have t := twice h
  have u := twice (h+1)
  push_cast at u
  have g := common h
  have bm : (h:ℤ) ≤ tri h := by
    linarith only [t,mul_nonneg (Int.natCast_nonneg h) (show 0≤(h:ℤ)-3 by omega)]
  have cm : 2 ≤ tetra (h+1) := by
    linarith only [g,mul_le_mul_of_nonneg_left bm (show 0≤(h:ℤ)+1 by omega),
      mul_nonneg (show 0≤(h:ℤ)-3 by omega) (show 0≤(h:ℤ)+1 by omega),lo]
  have cp : 0 ≤ 3*tri h-2*h := by omega
  have cq : 2 ≤ (h:ℤ)+1-2*tri (h+1)+3*tetra (h+1) := by
    linarith only [lo,g,u,mul_le_mul_of_nonneg_left bm (show 0≤(h:ℤ)+1 by omega)]
  have cr : 2 ≤ 3*tetra (h+1)-tri (h+1) := by
    linarith only [lo,g,u,mul_le_mul_of_nonneg_left bm (show 0≤(h:ℤ)+1 by omega),
      mul_nonneg (show 0≤(h:ℤ)-3 by omega) (show 0≤(h:ℤ)+1 by omega)]
  have zp : 0≤((h:ℤ)-1)*x.2.2 := mul_nonneg (by omega) c
  simp only [gap]
  refine ⟨?_,?_,?_⟩
  · linarith only [a,zp,mul_le_mul_of_nonneg_right cm (show 0≤x.1 by omega),
      mul_nonneg (show 0≤tri h by omega) b]
  · linarith only [a,zp,mul_le_mul_of_nonneg_right cr (show 0≤x.1 by omega),
      mul_nonneg cp b,mul_nonneg (Int.natCast_nonneg h) b]
  · linarith only [a,zp,mul_le_mul_of_nonneg_right cq (show 0≤x.1 by omega),
      mul_nonneg cp b]

private theorem high_odd {n : ℕ} (w : wt n=h) (hi : 3≤h) (sy : Small y) (sz : Small z)
    (d : det (lead h n) y z=1 ∨ det (lead h n) y z= -1) : n%2=1 := by
  by_contra no
  have e : n=2*(n/2) := by omega
  have t := w
  rw [e,wt_even] at t
  have f := fixed_lead (n/2)
  rw [t] at f
  rw [e,lead_zero _ (by omega : 0<h)] at d
  obtain ⟨a,b,c⟩ := large_last hi f
  rcases sy with rfl|rfl|rfl <;> rcases sz with rfl|rfl|rfl <;>
    norm_num [det] at d <;> omega

theorem two_full {x y z : ℕ} (hi : 3≤h) (wx : wt x=h ∨ wt x+1=h)
    (wy : wt y=h) (wz : wt z=h) (cy : y<2^(h+1)) (cz : z<2^(h+1))
    (d : minor h x y z ^2=1) : x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  rcases wx with full|lt
  · have sy : Shape (lead h y) := by rw [← wy]; exact shapes y (by rw [wy]; exact cy)
    have sz : Shape (lead h z) := by rw [← wz]; exact shapes z (by rw [wz]; exact cz)
    have e : det (lead h x) (lead h y) (lead h z)=1 ∨
        det (lead h x) (lead h y) (lead h z)= -1 := by
      rw [lead_det]
      rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
      omega
    obtain ⟨a,b⟩ := reduce_pair sy sz e
    exact ⟨high_odd full hi a b e,single_odd wy hi cy a,single_odd wz hi cz b⟩
  exact (drop_one (Or.inr lt) wy wz (by omega) cy cz d).2 hi

end Thin

end WordBases.Window.Head
