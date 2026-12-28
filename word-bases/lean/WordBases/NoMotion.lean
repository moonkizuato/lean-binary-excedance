module
public import WordBases.MovingPair

/-! No row of an equal-weight terminal triple can move its first gap
through an infinite set of unit determinants, at any height. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

private theorem straight {x : Row} (f : Fixed x) (t : ℤ)
    (h : -x.1+x.2.1+t*x.2.2=0) : x=(3,3,1) := by
  obtain ⟨_,_,c,_,lt,low|⟨le,_,eq⟩⟩ := f.bounds
  · rw [low.2,mul_zero] at h
    omega
  apply eq
  by_cases u : 0 ≤ t
  · have := mul_nonneg u c
    omega
  · have := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) c
    omega

private theorem bare {y z : Row} (f : Fixed y) (g : Fixed z)
    (p : det (0,1,0) y z = 1) (q : det (1,0,0) y z = -1) : False := by
  let t := y.1*z.2.1-y.2.1*z.1
  simp only [det,zero_mul,one_mul,zero_add,add_zero] at p q
  have hy := straight f t (by
    unfold t
    have a := congrArg (fun n : ℤ => n*y.2.1) p
    have b := congrArg (fun n : ℤ => n*y.1) q
    linarith)
  have hz := straight g t (by
    unfold t
    have a := congrArg (fun n : ℤ => n*z.2.1) p
    have b := congrArg (fun n : ℤ => n*z.1) q
    linarith)
  simp [hy,hz] at p

private theorem reduced {u v y z : Row} (h : Ready u v)
    (fv : Fixed v) (fy : Fixed y) (fz : Fixed z) (p : det u y z = 1) (q : det v y z = -1) :
    ∃ w : Row, Fixed w ∧ det u (1,0,0) w = 1 ∧
      area u v*w.2.1=u.2.1+v.2.1 := by
  have zero := h.zero
  have hp : det (0,u.2.1,u.2.2) y z=1 := by
    unfold det at p ⊢
    rw [zero] at p
    exact p
  rcases one_pure h.residue fy fz hp q with rfl|rfl
  · refine ⟨z,fz,p,?_⟩
    simp only [det,zero,zero_mul,zero_add,one_mul] at p q
    unfold area
    have a := congrArg (fun n : ℤ => n*v.2.1) p
    have b := congrArg (fun n : ℤ => n*u.2.1) q
    linarith
  · have neg : det u (1,0,0) y = -1 := by unfold det at p ⊢; linarith
    have sign : det v (1,0,0) y = 1 := by unfold det at q ⊢; linarith
    simp only [det,zero,zero_mul,zero_add,one_mul] at neg sign
    have a := congrArg (fun n : ℤ => n*v.2.1) neg
    have b := congrArg (fun n : ℤ => n*u.2.1) sign
    have bad : area u v*y.2.1 = -(u.2.1+v.2.1) := by unfold area; linarith
    exfalso
    have hv := fv.bounds.middle
    have pos := mul_nonneg h.positive.le fy.bounds.middle
    have := h.lower
    omega

theorem Orbit.impossible {u v y z : Row} (h : Orbit u v) (fv : Fixed v) (fy : Fixed y)
    (fz : Fixed z) (p : det u y z = 1) (q : det v y z = -1) : False := by
  cases h with
  | empty => exact bare fy fz p q
  | first =>
    obtain ⟨w,f,sign,e⟩ := reduced ready1 fv fy fz p q
    have b : w.2.1=5 := by
      change (1:ℤ)*w.2.1=5 at e
      omega
    have c : w.2.2=0 := f.bounds.shape.elim (fun a => a.2) (fun a => (a.2.1 b).elim)
    simp [det,b,c] at sign
  | again =>
    obtain ⟨w,_,_,e⟩ := reduced ready2 fv fy fz p q
    change 17*w.2.1=19 at e
    omega
  | growing h lt =>
    obtain ⟨w,f,_,e⟩ := reduced h fv fy fz p q
    have hv := fv.bounds.middle
    have u0 := h.lower
    have lo := f.bounds.middle
    have wp : 1 ≤ w.2.1 := by
      by_contra q0
      rw [show w.2.1=0 by omega,mul_zero] at e
      omega
    have := mul_le_mul_of_nonneg_left wp h.positive.le
    unfold excess at lt
    omega
  | rejected r => exact r.impossible y z p


theorem no_positive {h s r m n : ℕ} (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (p : minor h r m n = 1) (q : minor h (2^s+r) m n = 1) : False := by
  have wv : wt (2^s+r) = h := by simpa [stretch,wr] using stretch_weight bound 0
  have o := pair bound width
  rw [wr] at o
  have fv := fixed_lead (2^s+r)
  have fy := fixed_lead m
  have fz := fixed_lead n
  rw [wv] at fv
  rw [wm] at fy
  rw [wn] at fz
  apply o.impossible fv fy fz
  · have e := lead_det h r m n
    rw [p] at e
    simp only [opposite,det] at e ⊢
    linarith
  · rw [lead_det,q]

end WordBases.Window.Head

namespace WordBases.Window
open SequenceProofs RisingRows
variable {h s r m n : ℕ}

/-- At every height, removing a leading one cannot preserve a signed
unit on the three highest columns of three equal weights. -/
theorem no_slide_all (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (u : (minor h r m n)^2 = 1) (e : minor h (2^s+r) m n = minor h r m n) :
    False := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u
  rcases u with ⟨p,_⟩|⟨p,_⟩
  · exact Head.no_positive bound width wr wm wn p (e.trans p)
  · have swap (x : ℕ) : minor h x n m = -minor h x m n := by
      unfold minor vol pos neg
      push_cast
      ring
    apply Head.no_positive bound width wr wn wm
    · rw [swap,p,neg_neg]
    · rw [swap,e,p,neg_neg]

end WordBases.Window
