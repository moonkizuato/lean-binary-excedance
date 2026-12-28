module
public import WordBases.ShiftDoubleSlope

/-! Outside the window the signed error from the step function is
convex and its first increment is at least the width. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


theorem binomial_min (p : 0<u) (h : u<n) : n≤n.choose u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases e : u=n
    · rw [e];simp
    cases u with
    | zero => omega
    | succ u =>
      have a := ih (u:=u+1) (by omega) (by omega)
      have b := Nat.choose_pos (show u≤n by omega)
      rw [Nat.choose_succ_succ']
      omega

def growth (n u y : ℕ) : ℤ := sign n u * (value (n+1) u y-1)

theorem sign_sq (n u : ℕ) : sign n u*sign n u=1 := by
  rcases Int.natAbs_eq_iff.mp (sign_abs n u) with e|e <;> rw [e] <;> decide

theorem reconstruct (n u y : ℕ) : value (n+1) u y=1+sign n u*growth n u y := by
  rw [growth,← mul_assoc,sign_sq,one_mul];ring

theorem at_edge (h : u ∈ Icc 1 (n+1)) : growth (n+1) u (n+2)=0 := by
  have := mem_Icc.mp h
  rw [growth,value_at h (mem_Icc.mpr (by omega)),ite_eq_left (by omega),sub_self,mul_zero]

theorem gains (h : u≤n) (l : n+1≤y) : growth n u (y+1)=growth n u y+slope n u y := by
  have d := diff_formula h (y:=y) (by omega)
  rw [growth,growth]
  calc
    _ = sign n u * (value (n+1) u y-1) +
      sign n u*(value (n+1) u (y+1)-value (n+1) u y) := by ring
    _ = _ := by rw [d,← mul_assoc (sign n u) (sign n u),sign_sq,one_mul]

theorem convex (h : u≤n) (l : n+1≤a) (r : a≤b) :
    ((b:ℤ)-a)*slope n u a ≤ growth n u b-growth n u a ∧
    growth n u b-growth n u a ≤ ((b:ℤ)-a)*slope n u b := by
  induction b,r using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have e : (slope n u a:ℤ)≤slope n u b := by exact_mod_cast slope_mono n u le
    have f : (slope n u b:ℤ)≤slope n u (b+1) := by exact_mod_cast slope_mono n u (Nat.le_succ b)
    have z : 0≤(b:ℤ)-a := by omega
    have g := mul_le_mul_of_nonneg_left f z
    rw [gains h (by omega),Nat.cast_succ]
    constructor
    · rw [show (b:ℤ)+1-a=(b-a)+1 by ring,add_mul,one_mul];omega
    rw [show (b:ℤ)+1-a=(b-a)+1 by ring,add_mul,one_mul];omega

theorem minimum (h : u ∈ Icc 1 (n+1)) (l : n+2≤b) :
    ((b:ℤ)-(n+2:ℕ))*(n+2:ℕ) ≤ growth (n+1) u b := by
  have t := mem_Icc.mp h
  have low := (convex t.2 (le_refl _) l).1
  rw [at_edge h,sub_zero,slope_initial t.2] at low
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast binomial_min t.1 (show u<n+2 by omega))
    (by omega)) low

end WordBases.Pieces.WindowPoly.Path.Shift.Double
