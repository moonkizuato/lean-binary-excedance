module
public import WordBases.ShiftCheck

/-! The exceptional possibility that the last term by itself is a unit
would force exact cancellation of the first two. Their cut positions forbid it. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


theorem between (l : a≤b) (h : a+b≤n) : n.choose a ≤ n.choose b := by
  by_cases e : 2*b≤n
  · exact mono_choose l e
  rw [← Nat.choose_symm (show b≤n by omega)]
  exact mono_choose (by omega) (by omega)

theorem tilt (l : a<b) (h : a+b<n) :
    b*n.choose a < (n-b)*n.choose b := by
  cases n with
  | zero => omega
  | succ n =>
    have low := between (n:=n) l.le (by omega)
    have pos := Nat.choose_pos (show a≤n+1 by omega)
    calc
      _ < (n+1-a)*(n+1).choose a := Nat.mul_lt_mul_of_pos_right (by omega) pos
      _ = (n+1)*n.choose a := by rw [mul_comm,← Nat.choose_mul_succ_eq,mul_comm]
      _ ≤ (n+1)*n.choose b := Nat.mul_le_mul_left _ low
      _ = _ := by rw [mul_comm,Nat.choose_mul_succ_eq,mul_comm]

def piece (n a u : ℕ) := (u:ℤ)*alt n a

theorem piece_abs (n a u : ℕ) : (piece n a u).natAbs=u*n.choose a := by
  simp [piece,alt,Int.natAbs_mul]

theorem two_live (l : a<u) (r : u≤b) (h : b<n) :
    piece n a u+piece n b (n-u) ≠ 0 := by
  intro eq
  have same : u*n.choose a=(n-u)*n.choose b := by
    rw [← piece_abs,← piece_abs]
    have neg : piece n a u= -piece n b (n-u) := by omega
    rw [neg,Int.natAbs_neg]
  rcases lt_trichotomy (a+b) n with left|middle|right
  · exact (tilt (show a<b by omega) left).not_ge
      ((Nat.mul_le_mul_right _ (show n-b≤n-u by omega)).trans
        (same.ge.trans (Nat.mul_le_mul_right _ r)))
  · have choose : n.choose b=n.choose a := (Nat.choose_symm_of_eq_add middle.symm).symm
    rw [choose] at same
    have align := Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (show a≤n by omega)) same
    have par : (-1:ℤ)^b=(-1:ℤ)^a := by
      have e : b=a+2*(u-a) := by omega
      rw [e,pow_add,pow_mul];simp
    have nz : 0<(piece n a u).natAbs := by
      rw [piece_abs]
      exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have p : piece n b (n-u)=piece n a u := by
      unfold piece alt
      rw [← align,par,choose]
    omega
  have v := tilt (show n-b<n-a by omega) (by omega : n-b+(n-a)<n)
  rw [Nat.choose_symm (by omega),Nat.choose_symm (by omega),show n-(n-a)=a by omega] at v
  exact v.not_ge ((Nat.mul_le_mul_right _ l.le).trans
    (same.le.trans (Nat.mul_le_mul_right _ (by omega))))

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
