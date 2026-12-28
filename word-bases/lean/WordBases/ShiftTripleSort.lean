module
public import WordBases.ShiftTripleLink

/-! Apply the sieve to the sorted folded values, then remove the choice
of sorting permutation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

variable {P Q R : Part}

theorem Live.gate (h : Live n P Q R) (l : pos n P≤pos n Q) (r : pos n Q≤pos n R) :
    Gate n (pos n P) (pos n Q) (pos n R) := by
  refine ⟨lt_of_le_of_ne l h.turn.turn.different,lt_of_le_of_ne r h.different,
    half n R,h.bound l,?_,h.prim⟩
  apply le_trans h.link
  rw [h.ok.1.fold,show n+2=n+1+1 by omega,add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by have := h.total;omega))
    (Nat.choose_pos (by have := half n P;omega))

theorem Live.small (h : Live n P Q R) (big : 16≤n) :
    pos n P≤2 ∧ pos n Q≤2 ∧ pos n R≤2 := by
  rcases le_total (pos n P) (pos n Q) with a|a
  · rcases le_total (pos n Q) (pos n R) with b|b
    · have := (h.gate a b).reduced big;omega
    rcases le_total (pos n P) (pos n R) with c|c
    · have := (h.swap.turn.gate c b).reduced big;omega
    have := (h.turn.turn.gate c a).reduced big;omega
  rcases le_total (pos n P) (pos n R) with b|b
  · have := (h.swap.gate a b).reduced big;omega
  rcases le_total (pos n Q) (pos n R) with c|c
  · have := (h.turn.gate c b).reduced big;omega
  have := (h.turn.swap.gate c a).reduced big;omega

theorem edge_gcd (h : 4≤n) (l : pos n P=1) (r : pos n Q=2) :
    n≤2*factor n P Q := by
  rw [factor,l,r]
  have z := Spare.link_choose (show 1≤2 by decide) (show 2≤n by omega)
  rw [Nat.choose_one_right n,Nat.choose_one_right 2,mul_comm] at z
  exact z

theorem Live.config (h : Live n P Q R) (big : 16≤n) (l : P.cut<Q.cut) (u : Q.cut<R.cut)
    (tail : Q.cut+R.len≤n) :
    P.cut=1 ∧ Q.cut=2 ∧ R.cut=n := by
  have x := h.small big
  have y := h.different
  have z := h.turn.different
  have d := h.turn.turn.different
  obtain ⟨a,b,c⟩ := h.ok
  unfold Good at a b c
  have e : R.cut=n ∧ ((pos n P=1 ∧ pos n Q=2) ∨ (pos n P=2 ∧ pos n Q=1)) := by
    unfold pos at *
    omega
  have t := h.turn.turn.link
  rw [term,piece_abs,e.1,Nat.choose_self,mul_one] at t
  have large : n≤2*(R.len+1) := by
    rcases e.2 with ⟨p,q⟩|⟨p,q⟩
    · exact (edge_gcd (by omega) p q).trans (Nat.mul_le_mul_left _ t)
    have f : factor n P Q=factor n Q P := Nat.gcd_comm _ _
    rw [f] at t
    exact (edge_gcd (by omega) q p).trans (Nat.mul_le_mul_left _ t)
  unfold pos at *
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
