module
public import WordBases.ShiftFactors

/-! At four heavy rows the first increment is unbounded. Different ratios at one width give distinct initial endpoints. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

def basic (N i p : ℕ) : Strip 3 :=
  three N 0 (ratio i*p) ((N+ratio i*p+p)/2)

theorem basic_ok (o : Odd N) (l : Odd p) (eq : N+1=(ratio i+1)*(ratio i*p)) :
    Center N 0 (basic N i p) := by
  let x := ratio i*p
  let y := (N+x+p)/2
  have six := ratio_low i
  have hp := l.pos
  have low : 6*p ≤ x := Nat.mul_le_mul_right _ six
  have high : 7*x ≤ N+1 := eq.symm ▸ Nat.mul_le_mul_right x (show 7≤ratio i+1 by omega)
  have even : y+y=N+x+p := by
    have ex : x=2*((2*i+3)*p) := by unfold x ratio;ring
    obtain ⟨u,hu⟩ := o
    obtain ⟨v,hv⟩ := l
    unfold y
    omega
  change Center N 0 (three N 0 x y)
  refine ⟨three_span (by omega) (by omega) (by omega),?_,?_⟩
  · intro j
    fin_cases j <;> simp [three] <;> omega
  exact three_score o (by omega) (by omega) (by omega) eq (Nat.zero_add _) (by omega)

theorem basic_diff (e : N+1=(ratio i+1)*(ratio i*p)) (h : N+1=(ratio j+1)*(ratio j*r))
    (same : basic N i p=basic N j r) : i=j := by
  have a : ratio i*p=ratio j*r := congrArg (fun C : Strip 3 => (C 0).hi) same
  have pos : 0<ratio j*r := Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at h;omega)
  rw [a] at e
  have b := Nat.eq_of_mul_eq_mul_right pos (e.symm.trans h)
  unfold ratio at b
  omega

theorem four (k l : ℕ) : ∃ s, l≤s ∧ k ≤ (added 0 (line s-4) 3).ncard := by
  obtain ⟨s,sl,h⟩ := factors k l
  choose p hp using h
  refine ⟨s,sl,?_⟩
  have a : (Set.univ : Set (Fin k)).ncard=k := by simp [Set.ncard_univ]
  rw [← a]
  apply count_by (fun i : Fin k => basic (line s) i (p i)) _ _ (by decide)
    (line_odd s) (by unfold line;omega)
  · intro i _
    exact basic_ok (line_odd s) (hp i).1 (hp i).2
  intro i _ j _ same
  exact Fin.ext (basic_diff (hp i).2 (hp j).2 same)

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
