module
public import WordBases.ShiftDoubleGrowth

/-! Two external heavy nodes cannot cancel enough to give a unit.
The same lower bound covers a single external node after the step. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


theorem middle (h : u ∈ Icc 1 (n+1)) (l : 2≤a) (r : n+2<b) :
    (b:ℤ)≤a*growth (n+1) u b := by
  have v := minimum h r.le
  have c : 1≤(b:ℤ)-(n+2:ℕ) := by omega
  have t := mul_le_mul_of_nonneg_right c (show (0:ℤ)≤(n+2:ℕ) by omega)
  have z := mul_le_mul_of_nonneg_left (show (1:ℤ)≤(n+2:ℕ) by omega)
    (show 0≤(b:ℤ)-(n+2:ℕ) by omega)
  have g := mul_le_mul_of_nonneg_right (show (2:ℤ)≤a by omega)
    (show 0≤growth (n+1) u b by omega)
  omega

theorem upper (h : u ∈ Icc 1 (n+1)) (la : n+2≤a) (ab : a<b) :
    (b:ℤ)-a+2 ≤ a*growth (n+1) u b - b*growth (n+1) u a := by
  have t := mem_Icc.mp h
  have ga := (convex t.2 (le_refl _) la).2
  rw [at_edge h,sub_zero] at ga
  have gb := (convex t.2 la ab.le).1
  let S : ℤ := slope (n+1) u a
  have hs : 2≤S := by
    have l := slope_mono (n+1) u la
    rw [slope_initial t.2] at l
    have b0 := binomial_min t.1 (show u<n+2 by omega)
    unfold S
    exact_mod_cast le_trans (show 2≤n+2 by omega) (b0.trans l)
  have c : 1≤(b:ℤ)-a := by omega
  calc
    _ ≤ ((b:ℤ)-a)*((n+2:ℕ)*S) := by
      have v := mul_le_mul_of_nonneg_left (show (4:ℤ)≤(n+2:ℕ)*S from
        le_trans (le_of_eq (by norm_num : (4:ℤ)=2*2))
          (mul_le_mul (by omega) hs (by omega) (by omega))) (show 0≤(b:ℤ)-a by omega)
      omega
    _ = (a:ℤ)*(((b:ℤ)-a)*S)-((b:ℤ)-a)*(((a:ℤ)-(n+2:ℕ))*S) := by ring
    _ ≤ (a:ℤ)*(growth (n+1) u b-growth (n+1) u a)-((b:ℤ)-a)*growth (n+1) u a := by
      exact sub_le_sub (mul_le_mul_of_nonneg_left gb (by omega))
        (mul_le_mul_of_nonneg_left ga (by omega))
    _ = _ := by ring

theorem large (h : u ∈ Icc 1 (n+1)) (ua : u<a) (ab : a<b) (rb : n+2<b) :
    2≤(cross (n+2) u a b).natAbs := by
  have t := mem_Icc.mp h
  have two : 2≤a := by omega
  by_cases la : n+2≤a
  · have gap := upper h la ab
    rw [cross,reconstruct (n+1),reconstruct (n+1) u a]
    rcases Int.natAbs_eq_iff.mp (sign_abs (n+1) u) with e|e <;>
      rw [e] <;> simp only [Nat.cast_one,neg_mul,one_mul,mul_add,mul_one,mul_neg] <;> omega
  have gap := middle h two rb
  rw [cross,value_at h (y:=a) (mem_Icc.mpr (by omega)),ite_eq_left ua,reconstruct (n+1)]
  rcases Int.natAbs_eq_iff.mp (sign_abs (n+1) u) with e|e <;>
    rw [e] <;> simp only [Nat.cast_one,neg_mul,one_mul,mul_add,mul_one,mul_neg] <;> omega

end WordBases.Pieces.WindowPoly.Path.Shift.Double
