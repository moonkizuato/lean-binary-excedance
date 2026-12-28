module
public import WordBases.ShiftEnclose

/-! A common width for many different adjacent ratios. All multipliers are odd. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

def line (s : ℕ) := 84*s+41

theorem line_odd (s : ℕ) : Odd (line s) := ⟨42*s+20,by unfold line;omega⟩

def ratio (i : ℕ) := 4*i+6

theorem ratio_low (i : ℕ) : 6 ≤ ratio i := by unfold ratio;omega

theorem simultaneous_factors (k : ℕ) :
    ∃ R, Odd R ∧ ∀ i<k, ∃ p, Odd p ∧ 42*R=(ratio i+1)*(ratio i*p) := by
  induction k with
  | zero => exact ⟨1,⟨0,rfl⟩,by omega⟩
  | succ k ih =>
    obtain ⟨R,o,all⟩ := ih
    let z := (2*k+3)*(4*k+7)
    have zo : Odd z := Odd.mul (show Odd (2*k+3) from ⟨k+1,by omega⟩)
       (show Odd (4*k+7) from ⟨2*k+3,by omega⟩)
    refine ⟨R*z,o.mul zo,?_⟩
    intro i hi
    rcases (show i≤k by omega).eq_or_lt with e|l
    · subst i
      refine ⟨21*R,(show Odd 21 from ⟨10,rfl⟩).mul o,?_⟩
      unfold z ratio
      ring
    obtain ⟨p,b,h⟩ := all i l
    refine ⟨p*z,b.mul zo,?_⟩
    rw [← mul_assoc 42,h];ring

theorem factors (k l : ℕ) :
    ∃ s, l≤s ∧ ∀ i : Fin k, ∃ p, Odd p ∧ line s+1=(ratio i+1)*(ratio i*p) := by
  obtain ⟨R,o,all⟩ := simultaneous_factors k
  have z : Odd (2*l+1) := ⟨l,rfl⟩
  obtain ⟨s,e⟩ := o.mul z
  have h := Nat.le_mul_of_pos_left (2*l+1) o.pos
  refine ⟨s,by omega,?_⟩
  intro i
  obtain ⟨p,b,t⟩ := all i i.isLt
  refine ⟨p*(2*l+1),b.mul z,?_⟩
  calc
    _ = 42*(R*(2*l+1)) := by rw [e];unfold line;omega
    _ = _ := by rw [← mul_assoc 42,t];ring

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
