module
public import WordBases.SecondCases

/-! One-bit descent at all heights for equal triples at most two
bits longer than their common weight. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {h x y z : ℕ}

private theorem both_short (hi : 3≤h)
    (a : wt x=h) (b : wt y=h) (c : wt z=h) (u : y<2^(h+1)) (v : z<2^(h+1))
    (e : Unit3 (lead h x) (lead h y) (lead h z)) : Ended x y z := by
  apply Thin.two_full hi (.inl a) b c u v
  unfold Unit3 at e
  rw [lead_det] at e
  rcases (show minor h x y z=1 ∨ minor h x y z= -1 by omega) with d|d <;> rw [d] <;> decide

theorem all_equal (hi : 3≤h) (a : wt x=h) (b : wt y=h) (c : wt z=h)
    (s : x<2^(h+2)) (t : y<2^(h+2)) (u : z<2^(h+2)) (d : minor h x y z ^2=1) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have e : Unit3 (lead h x) (lead h y) (lead h z) := by
    rw [Unit3,lead_det]
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
    omega
  have lx (n : ¬x<2^(h+1)) : Long h x := by
    rw [← a] at s n e ⊢
    exact two_zeros _ s (by omega) e.primitive
  have ly (n : ¬y<2^(h+1)) : Long h y := by
    rw [← b] at t n e ⊢
    exact two_zeros _ t (by omega) e.rot.primitive
  have lz (n : ¬z<2^(h+1)) : Long h z := by
    rw [← c] at u n e ⊢
    exact two_zeros _ u (by omega) e.rot.rot.primitive
  by_cases p : x<2^(h+1)
  · by_cases q : y<2^(h+1)
    · exact (both_short hi c a b p q e.rot.rot).rot
    by_cases r : z<2^(h+1)
    · exact (both_short hi b c a r p e.rot).rot.rot
    exact (two_long hi (ly q) (lz r) (classify a s e.primitive) e.rot).rot.rot
  by_cases q : y<2^(h+1)
  · by_cases r : z<2^(h+1)
    · exact both_short hi a b c q r e
    exact (two_long hi (lz r) (lx p) (classify b t e.rot.primitive) e.rot.rot).rot
  exact two_long hi (lx p) (ly q) (classify c u e.rot.rot.primitive) e

end Second

end WordBases.Window.Head
