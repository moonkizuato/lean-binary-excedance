module
public import WordBases.ShiftTwoTerms

/-! Fold each cut to the nearer endpoint. The sign is still computed
from the original position. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


structure Part where
  cut : ℕ
  len : ℕ

def pos (n : ℕ) (P : Part) := min P.cut (n-P.cut)
def term (n : ℕ) (P : Part) := piece n P.cut P.len

def Good (n : ℕ) (P : Part) : Prop :=
  0<P.cut ∧ P.cut≤n ∧ 0<P.len ∧ (P.cut=n → P.len+2≤n)

structure Live (n : ℕ) (P Q R : Part) : Prop where
  ok : Good n P ∧ Good n Q ∧ Good n R
  diff : P.cut≠Q.cut ∧ Q.cut≠R.cut ∧ R.cut≠P.cut
  total : P.len+Q.len+R.len≤n+1
  unit : (term n P+term n Q+term n R).natAbs=1
  pairs : term n P+term n Q≠0 ∧ term n Q+term n R≠0 ∧ term n R+term n P≠0

variable {P Q R : Part}

theorem half (n : ℕ) (P : Part) : 2*pos n P≤n := by unfold pos;omega

theorem Good.fold (h : Good n P) :
    (term n P).natAbs=P.len*n.choose (pos n P) := by
  unfold term pos
  rw [piece_abs]
  rcases le_total P.cut (n-P.cut) with l|l
  · rw [min_eq_left l]
  rw [min_eq_right l,Nat.choose_symm h.2.1]

theorem Good.endpoint (h : Good n P) (z : pos n P=0) : P.cut=n := by
  unfold Good at h
  unfold pos at z
  omega

theorem Good.big (h : Good n P) (l : P.cut<n) : n≤(term n P).natAbs := by
  rw [term,piece_abs]
  exact (Double.binomial_min h.1 l).trans (Nat.le_mul_of_pos_left _ h.2.2.1)

theorem Good.dvd (h : Good n P) (d : ℕ) (g : d ∣ n.choose (pos n P)) :
    (d:ℤ) ∣ term n P := by
  rw [← Int.natAbs_dvd_natAbs,h.fold,Int.natAbs_natCast]
  exact dvd_mul_of_dvd_right g _

theorem Live.turn (h : Live n P Q R) : Live n Q R P := by
  rcases h with ⟨⟨a,b,c⟩,⟨ab,bc,ca⟩,f,g,⟨l,m,r⟩⟩
  exact ⟨⟨b,c,a⟩,⟨bc,ca,ab⟩,by omega,by omega,⟨m,r,l⟩⟩

theorem Live.swap (h : Live n P Q R) : Live n Q P R := by
  rcases h with ⟨⟨a,b,c⟩,⟨ab,bc,ca⟩,f,g,⟨l,m,r⟩⟩
  exact ⟨⟨b,a,c⟩,⟨ab.symm,ca.symm,bc.symm⟩,by omega,by omega,by omega⟩

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
