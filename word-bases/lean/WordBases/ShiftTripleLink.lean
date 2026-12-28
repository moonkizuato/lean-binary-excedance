module
public import WordBases.ShiftParts

/-! The largest binomial is controlled by the second, and their gcd by
the smallest. Repeated folded positions cannot occur. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

variable {P Q R : Part}

def factor (n : ℕ) (Q R : Part) := Nat.gcd (n.choose (pos n Q)) (n.choose (pos n R))

theorem Live.prim (h : Live n P Q R) : Nat.Coprime (n.choose (pos n P)) (factor n Q R) := by
  let D := Nat.gcd (n.choose (pos n P)) (factor n Q R)
  have l := h.ok.1.dvd D (Nat.gcd_dvd_left _ _)
  have m := h.ok.2.1.dvd D ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have r := h.ok.2.2.dvd D ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have b := Int.natAbs_dvd_natAbs.mpr (dvd_add (dvd_add l m) r)
  rw [Int.natAbs_natCast,h.unit] at b
  exact Nat.eq_one_of_dvd_one b

theorem Live.link (h : Live n P Q R) :
    factor n Q R ≤ (term n P).natAbs+1 := by
  have m := h.ok.2.1.dvd (factor n Q R) (Nat.gcd_dvd_left _ _)
  have r := h.ok.2.2.dvd (factor n Q R) (Nat.gcd_dvd_right _ _)
  have d := Int.natAbs_dvd_natAbs.mpr (dvd_add m r)
  rw [Int.natAbs_natCast] at d
  have e : 0<(term n Q+term n R).natAbs := Int.natAbs_pos.mpr h.pairs.2.1
  have l := Nat.le_of_dvd e d
  have := h.unit
  omega

theorem Live.bound (h : Live n P Q R) (l : pos n P≤pos n Q) :
    n.choose (pos n R) ≤ (n+2)*n.choose (pos n Q) := by
  have f := h.ok.1.fold
  have g := h.ok.2.1.fold
  have a := h.unit
  have l1 := h.total
  have x := (Nat.mul_le_mul_left P.len (mono_choose l (half n Q)))
  have b := Nat.mul_le_mul_right (n.choose (pos n Q)) (show P.len+Q.len≤n+1 by omega)
  rw [add_mul] at b
  have c : 1≤n.choose (pos n Q) := Nat.choose_pos (by have := half n Q;omega)
  have d : n.choose (pos n R)≤(term n R).natAbs := by
    rw [h.ok.2.2.fold]
    exact Nat.le_mul_of_pos_left _ h.ok.2.2.2.2.1
  rw [show n+2=n+1+1 by omega,add_mul,one_mul]
  omega

theorem Live.different (h : Live n P Q R) : pos n Q≠pos n R := by
  intro e
  have x := h.prim
  have d := h.link
  unfold factor at x d
  rw [e,Nat.gcd_self] at x d
  have z : 0<pos n R := by
    by_contra! k
    have q := h.ok.2.1.endpoint (by omega)
    have r := h.ok.2.2.endpoint (by omega)
    exact h.diff.2.1 (q.trans r.symm)
  have p0 : 0<pos n P := by
    by_contra! k
    have p := h.ok.1.endpoint (by omega)
    have b := h.ok.1.2.2.2 p
    rw [term,piece_abs,p,Nat.choose_self,mul_one] at d
    have := Double.binomial_min z (show pos n R<n by have := half n R;omega)
    omega
  have low {i j} (a : 0 < i) (b : i≤j) (c : 2*j≤n) :
      1<Nat.gcd (n.choose i) (n.choose j) :=
    lt_of_lt_of_le (Nat.one_lt_two_pow a.ne') (Spare.link_pow a b c)
  have w := x.gcd_eq_one
  rcases le_total (pos n P) (pos n R) with l|l
  · have := low p0 l (half n R);omega
  rw [Nat.gcd_comm] at w
  have := low z l (half n P)
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
