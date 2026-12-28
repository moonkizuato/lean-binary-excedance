module

public import Sharp

/-! Low-weight words as lattice points.  Coordinates are indexed from zero. -/
@[expose] public section
namespace WordBases
open SequenceProofs

abbrev Pt := ℕ × ℕ

/-- Zero or a power of two. -/
def powCode : ℕ → ℕ
  | 0 => 0
  | a+1 => 2^a

/-- A positive word with one or two ones. Its code is the first coordinate. -/
def pt (a b : ℕ) : Pt :=
  ((2 * powCode a + 1) * 2^b, powCode a * 3^b)

def Valid (p : Pt) : Prop := p = (0,0) ∨ ∃ a b, p = pt a b

theorem light {n : ℕ} (h : wt n ≤ 1) : ∃ a, n = powCode a := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨0,rfl⟩
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, wt_even] at h
      obtain ⟨a,ha⟩ := ih h
      rw [Nat.bit_false, ha]
      cases a with
      | zero => exact ⟨0,rfl⟩
      | succ a => exact ⟨a+2, by simp only [powCode, pow_succ']⟩
    | true =>
      rw [Nat.bit_true, wt_odd] at h
      have hn : n = 0 := by
        by_contra hn
        have := Tags.wt_pos (Nat.pos_of_ne_zero hn)
        omega
      exact ⟨1, by rw [hn]; rfl⟩

theorem to_point {n : ℕ} (h : wt n ≤ 2) : ∃ p : Pt, Valid p ∧ n = p.1 := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨(0,0), Or.inl rfl, rfl⟩
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, wt_even] at h
      obtain ⟨p, hp, eq⟩ := ih h
      rw [Nat.bit_false, eq]
      rcases hp with h0 | ⟨a,b,rfl⟩
      · exact ⟨(0,0), Or.inl rfl, by rw [h0]; rfl⟩
      · exact ⟨pt a (b+1), Or.inr ⟨_,_,rfl⟩, by simp only [pt, pow_succ]; ring⟩
    | true =>
      rw [Nat.bit_true, wt_odd] at h
      obtain ⟨a,ha⟩ := light (show wt n ≤ 1 by omega)
      exact ⟨pt a 0, Or.inr ⟨_,_,rfl⟩, by simp [ha, pt]⟩

def Fits (p : Pt) : Prop :=
  wt p.1 ≤ 2 ∧ ∃ s : ℤ, s^2 = 1 ∧
    (row p.1 0 : ℤ) = s*(1-2*(p.1:ℤ)+6*(p.2:ℤ)) ∧
    (row p.1 1 : ℤ) = s*(6*(p.2:ℤ)-p.1) ∧
    (row p.1 2 : ℤ) = s*(p.2:ℤ)

theorem single_row (a : ℕ) :
    wt (2^a) = 1 ∧ (row (2^a) 0 : ℤ) = 2*(2:ℤ)^a - 1 ∧
    (row (2^a) 1 : ℤ) = (2:ℤ)^a := by
  induction a with
  | zero =>
    change wt (2*0+1) = 1 ∧ (row (2*0+1) 0 : ℤ) = 2*(2:ℤ)^0-1 ∧
      (row (2*0+1) (0+1) : ℤ) = (2:ℤ)^0
    rw [wt_odd, row_odd_zero, row_odd_succ]
    simp
  | succ a ih =>
    obtain ⟨hw,h0,h1⟩ := ih
    rw [pow_succ' (2:ℕ), wt_even, hw, row_even, row_even,
        row_vanish (show wt (2^a) < 1+1 by omega)]
    push_cast
    rw [h0, h1]
    constructor
    · trivial
    constructor <;> ring

private theorem fits_core (a : ℕ) : Fits (pt a 0) := by
  cases a with
  | zero =>
    change Fits (1,0)
    obtain ⟨hw,h0,h1⟩ := single_row 0
    simp only [pow_zero] at hw h0 h1
    refine ⟨hw.le.trans (by decide), -1, by decide, ?_, ?_, ?_⟩
    · simp [h0]
    · simp [h1]
    · simp [row_vanish (show wt 1 < 2 by omega)]
  | succ a =>
    obtain ⟨hw,h0,h1⟩ := single_row a
    simp only [Fits, pt, powCode, pow_zero, mul_one, wt_odd, hw]
    refine ⟨le_rfl,1, by decide, ?_, ?_, ?_⟩
    · rw [row_odd_zero, h0]; push_cast; ring
    · rw [row_odd_succ _ 0]; push_cast; rw [h0,h1]; ring
    · rw [row_odd_succ _ 1, row_vanish (show wt (2^a) < 2 by omega)]
      simp [h1]

private theorem fits_shift {p : Pt} (h : Fits p) : Fits (2*p.1,3*p.2) := by
  rcases h with ⟨hw, s, hs, h0,h1,h2⟩
  simp only [Fits, wt_even]
  refine ⟨hw,s,hs,?_,?_,?_⟩
  · rw [row_even]; push_cast; rw [h0,h1]; ring
  · rw [row_even]; push_cast; rw [h1,h2]; ring
  · rw [row_even, row_vanish (show wt p.1 < 2+1 by omega)]
    push_cast
    rw [h2]
    ring

theorem Valid.fits {p : Pt} (h : Valid p) : Fits p := by
  rcases h with rfl | ⟨a,b,rfl⟩
  · refine ⟨by simp,1,by decide,?_⟩
    simp
  · induction b with
    | zero => exact fits_core a
    | succ b ih =>
      rw [show pt a (b+1) = (2*(pt a b).1,3*(pt a b).2) by
        simp only [pt, pow_succ]
        congr 1 <;> ring]
      exact fits_shift ih

def pos (p q r : Pt) : ℕ := p.1*r.2 + q.1*p.2 + r.1*q.2
def neg (p q r : Pt) : ℕ := q.1*r.2 + r.1*p.2 + p.1*q.2
def area (p q r : Pt) : ℤ := (pos p q r : ℤ) - neg p q r
def UnitArea (p q r : Pt) : Prop := area p q r = 1 ∨ area p q r = -1

theorem area_poly (p q r : Pt) :
    area p q r = ((p.1:ℤ)-q.1)*r.2 + ((r.1:ℤ)-p.1)*q.2 + ((q.1:ℤ)-r.1)*p.2 := by
  unfold area pos neg
  push_cast
  ring

theorem area_rot (p q r : Pt) : area q r p = area p q r := by
  rw [area_poly, area_poly]; ring

theorem area_swap (p q r : Pt) : area q p r = -area p q r := by
  rw [area_poly, area_poly]; ring

theorem area_iff {X : Fin 3 → ℕ} {p q r : Pt}
    (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h0 : X 0 = p.1) (h1 : X 1 = q.1) (h2 : X 2 = r.1) :
    Sharp.IsUnitFamily X ↔ UnitArea p q r := by
  obtain ⟨wp,s,es,p0,p1,p2⟩ := hp.fits
  obtain ⟨wq,t,et,q0,q1,q2⟩ := hq.fits
  obtain ⟨wr,u,eu,r0,r1,r2⟩ := hr.fits
  have hw : ∀ i, wt (X i) < 3 := by
    intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with h|h|h <;> subst i
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
  have det : (Sharp.prefixMatrix X).det = s*t*u*area p q r := by
    rw [Matrix.det_fin_three]
    simp only [Sharp.prefixMatrix, Sharp.sub, Matrix.of_apply, Sharp.rows, h0,h1,h2,
      Fin.val_zero, Fin.val_one, show (2:Fin 3).val = 2 by rfl, p0,p1,p2,q0,q1,q2,r0,r1,r2]
    rw [area_poly]
    ring
  rw [Sharp.IsUnitFamily, and_iff_right hw, det, mul_pow, mul_pow, mul_pow, es,et,eu]
  simp only [one_mul, UnitArea, sq, Int.mul_eq_one_iff_eq_one_or_neg_one, and_self]

end WordBases
