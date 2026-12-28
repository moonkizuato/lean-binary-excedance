module
public import WordBases.GapNormal

/-! A suffix whose first zero is at ambient height two cannot give
two distinct first gaps, even with no bound on the other zeros. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {u v y z : Row} {a : ℤ}

private theorem tri_large (i j : ℕ) : tri j ≤ tri (i+j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j=i+j+1 by omega,tri]
    omega

private theorem lower (f : Fixed y) (k : ℕ) :
    3 ≤ (gap (k+2) y).1 ∧ 3 ≤ (gap (k+2) y).2.1 := by
  have r := f.bounds.first
  have t : 3≤tri (k+2+1) := tri_large k 3
  simp only [gap]
  push_cast
  constructor
  · nlinarith only [r,Nat.cast_nonneg (α:=ℤ) k]
  · have h := mul_nonneg (show (0:ℤ)≤k+2 by omega) f.bounds.middle
    nlinarith

theorem Fixed.middle_test (f : Fixed y) (p : 0<y.2.2) :
    3≤y.2.1 ∧ y.2.1≠11 ∧ y.2.1≠13 := by
  cases f with
  | low => exact (lt_irrefl _ p).elim
  | @next x k g =>
    refine ⟨(lower g k).2,?_⟩
    rcases k with _|_|_|k
    · cases g with
      | low a ha par =>
        simp [gap,tri]
        omega
      | @next w i u =>
        obtain ⟨c,d⟩ := lower u i
        change 3*(gap (i+2) w).1+2*(gap (i+2) w).2.1≠11 ∧
          3*(gap (i+2) w).1+2*(gap (i+2) w).2.1≠13
        omega
    · simp [gap,tri]
      omega
    · simp [gap,tri]
      omega
    · have b : 15≤tri (k+3+2+1) := by
        rw [show k+3+2+1=k+6 by omega]
        exact tri_large k 6
      have l := g.bounds.first
      have h := mul_nonneg (show (0:ℤ)≤k+3+2 by omega) g.bounds.middle
      simp only [gap]
      push_cast
      constructor <;> nlinarith

private theorem pivot (r : Ready u v) (fv : Fixed v) (fy : Fixed y) (fz : Fixed z)
    (t : Double a u v y z) :
    ∃ w : Row, 3≤w.2.1 ∧ w.2.1≠11 ∧ w.2.1≠13 ∧
        area u v*w.2.1=3*v.2.1+a*u.2.1 := by
  have pos := mul_pos t.lo (show 0<u.2.1 by linarith [r.lower])
  have v0 := fv.bounds.middle
  rcases t.one_pure fy fz r.zero r.residue with rfl|rfl
  · have p := t.light
    have q := t.full
    simp only [det,zero_mul,one_mul] at p q
    have c : 0<z.2.2 := by
      by_contra! bad
      rw [show z.2.2=0 by linarith [fz.bounds.last]] at q
      linarith [mul_nonneg fv.bounds.last fz.bounds.middle,t.lo]
    obtain ⟨l,b,d⟩ := fz.middle_test c
    refine ⟨z,l,b,d,?_⟩
    unfold area
    linarith only [congrArg (fun n : ℤ => n*v.2.1) p,congrArg (fun n : ℤ => n*u.2.1) q]
  · have p := t.light
    have q := t.full
    simp only [det,mul_one,mul_zero] at p q
    have e : area u v*y.2.1= -(3*v.2.1+a*u.2.1) := by
      unfold area
      linarith only [congrArg (fun n : ℤ => n*v.2.1) p,congrArg (fun n : ℤ => n*u.2.1) q]
    exfalso
    linarith [mul_nonneg r.positive.le fy.bounds.middle]

theorem first_forbidden (fy : Fixed y) (fz : Fixed z)
    (t : Double a (0,2,1) (3,3,1) y z) : False := by
  have fv : Fixed (3,3,1) := Fixed.next 0 (Fixed.low 1 le_rfl (.inl rfl))
  obtain ⟨w,_,e,f,p⟩ := pivot ready1 fv fy fz t
  change 1*w.2.1=3*3+a*2 at p
  have lo := t.lo
  have hi := t.hi
  omega

theorem next_forbidden (fy : Fixed y) (fz : Fixed z)
    (t : Double a (0,4,3) (9,15,7) y z) : False := by
  have fv : Fixed (9,15,7) := Fixed.next 0 (Fixed.next 0 (Fixed.low 1 le_rfl (.inl rfl)))
  obtain ⟨w,_,_,_,p⟩ := pivot ready2 fv fy fz t
  change 17*w.2.1=3*15+a*4 at p
  have lo := t.lo
  have hi := t.hi
  omega

theorem large_forbidden (r : Ready u v) (lt : 0 < excess u v)
    (fv : Fixed v) (fy : Fixed y) (fz : Fixed z) (t : Double a u v y z) : False := by
  obtain ⟨w,l,_,_,p⟩ := pivot r fv fy fz t
  have b := mul_le_mul_of_nonneg_left l r.positive.le
  have b' := mul_le_mul_of_nonneg_right t.hi (show 0≤u.2.1 by linarith [r.lower])
  unfold excess at lt
  linarith [r.lower]

end WordBases.Window.Head
