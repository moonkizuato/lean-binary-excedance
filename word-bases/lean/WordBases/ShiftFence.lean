module
public import WordBases.ShiftLarge

/-! A single pair of comparisons rules out a whole interval of largest
indices. Only the two extreme rows of the interval are evaluated. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


variable {L U R A z : ℕ}

theorem left_fence (g : Test n r s t) (lo : L≤t) (cap : m≤n) (hm : 2*L≤m)
    (hz : 0<z) (hL : z≤L) (f : (m+2)*m.choose (z-1)<m.choose L) : z≤s := by
  by_contra! small
  have top := g.cap
  have u : n.choose L ≤ (n+2)*1*n.choose (z-1) := by
    rw [mul_one]
    exact (mono_choose lo top).trans (g.jump.trans
      (Nat.mul_le_mul_left _ (mono_choose (by omega) (by omega))))
  have x := ratio_down (show z-1<L by omega) (by omega) cap u
  rw [mul_one] at x
  exact f.not_ge x

theorem right_fence (g : Test n r s t) (hi : t≤U) (low : z≤s) (half : U≤2*z) :
    t.choose s ≤ U.choose z := by
  have sU := g.st.le.trans hi
  apply le_trans (Nat.choose_le_choose s hi)
  rw [← Nat.choose_symm sU,← Nat.choose_symm (low.trans sU)]
  exact mono_choose (by omega) (by omega)

theorem constant_fence (g : Test n r s t) (hi : t≤U) (low : z≤s) (half : U≤2*z)
    (cap : m≤n) (hz : 0<z) (zm : z≤m) (f : n.choose r≤b) :
    m.choose z≤(m+2)*U.choose z*b := by
  have st := g.st
  have top := g.cap
  have v : n.choose z ≤ (n+2)*(U.choose z*b)*n.choose 0 := by
    rw [Nat.choose_zero_right,mul_one,← mul_assoc]
    exact (mono_choose low (by omega)).trans (g.middle.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (right_fence g hi low half)) f))
  have u := ratio_down hz zm cap v
  rwa [Nat.choose_zero_right,mul_one,← mul_assoc] at u

theorem fence (g : Test n r s t) (hi : t≤U) (low : z≤s) (half : U≤2*z)
    (cap : m≤n) (hz : 0<z) (zm : 2*z≤m) (rr : r≤R) :
    let K := U.choose z
    let X := if (U-1)*K<m then 1 else
      min (K*2^(U-1)) (if R<z then m.choose R else K*2^(U-1))
    m.choose z ≤ (m+2)*K*X := by
  dsimp only
  have st := g.st
  have top := g.cap
  have hk := right_fence g hi low half
  split
  · rename_i h
    have er : r=0 := by
      by_contra ne
      have x := (g.small (Nat.pos_of_ne_zero ne)).trans
        (Nat.mul_le_mul (show s≤U-1 by omega) hk)
      omega
    exact constant_fence g hi low half cap hz (by omega) (by simp [er])
  have e : n.choose r ≤ U.choose z*2^(U-1) :=
    g.lower.trans (Nat.mul_le_mul hk ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))
  have v := constant_fence g hi low half cap hz (by omega) e
  rcases min_choice (U.choose z*2^(U-1)) (if R<z then m.choose R else U.choose z*2^(U-1)) with f|f
  · rwa [f]
  rw [f]
  split
  · rename_i h
    apply ratio_down h (by omega) cap
    exact (mono_choose low (by omega)).trans (g.middle.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (mono_choose rr (by omega))))
  exact v

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
