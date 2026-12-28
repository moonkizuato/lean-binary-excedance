module
public import WordBases.ShiftSieve

/-! Two integer comparisons for large central rows. The first bounds
the separation of the two largest folded indices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


theorem exponential (h : 640≤t) : (2*t+2)^9*9^t < 10^t := by
  induction t,h using Nat.le_induction with
  | base => decide +kernel
  | succ t h ih =>
    have step : 9*(2*(t+1)+2)^9 ≤ 10*(2*t+2)^9 := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      gcongr <;> decide
    rw [pow_succ 9,pow_succ 10]
    calc
      _ = 9*(2*(t+1)+2)^9*9^t := by ring
      _ ≤ 10*(2*t+2)^9*9^t := Nat.mul_le_mul_right _ step
      _ = 10*((2*t+2)^9*9^t) := by ring
      _ < 10*10^t := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := Nat.mul_comm _ _

theorem spread (g : Test (2*t) r s t) :
    (t+(t-s))^(t-s) ≤ (2*t+2)*t^(t-s) := by
  have st := g.st
  let d := t-s
  have id : (2*t).choose t*t.choose d=(2*t).choose s*(t+d).choose d := by
    rw [show t.choose d=t.choose s from Nat.choose_symm st.le,Nat.choose_mul st.le]
    rw [show 2*t-s=t+d by unfold d;omega]
  have u : (t+d).choose d ≤ (2*t+2)*t.choose d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show s≤2*t by omega))
    rw [← id]
    exact (Nat.mul_le_mul_right _ g.jump).trans (le_of_eq (by ring))
  have l := compare_pow (show d≤t by unfold d;omega) (show t≤t+d by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show d≤t by unfold d;omega))
  exact l.trans ((Nat.mul_le_mul_left _ u).trans (le_of_eq (by unfold d;ring)))

theorem narrow (g : Test (2*t) r s t) (h : 640≤t) : 8*t<9*s := by
  by_contra! le
  have st := g.st
  let d := t-s
  have d1 : t≤d*9 := by unfold d;omega
  have u : 10^d ≤ (2*t+2)*9^d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<t^d by positivity)
    calc
      _ = (10*t)^d := (mul_pow _ _ _).symm
      _ ≤ (9*(t+d))^d := Nat.pow_le_pow_left (by omega) _
      _ = 9^d*(t+d)^d := mul_pow _ _ _
      _ ≤ 9^d*((2*t+2)*t^d) := Nat.mul_le_mul_left _ (spread g)
      _ = _ := by ring
  have z := Nat.pow_le_pow_left u 9
  rw [← pow_mul,mul_pow,← pow_mul] at z
  have v := Nat.pow_le_pow_left (show 9≤10 by decide) (d*9-t)
  have e := Nat.mul_lt_mul_of_pos_right (exponential h) (show 0<9^(d*9-t) by positivity)
  have b : 10^(d*9) < 10^(d*9) := calc
    _ ≤ _ := z
    _ = (2*t+2)^9*9^t*9^(d*9-t) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le d1]
    _ < _ := e
    _ ≤ 10^t*10^(d*9-t) := Nat.mul_le_mul_left _ v
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le d1]
  exact (lt_irrefl _ b)

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
