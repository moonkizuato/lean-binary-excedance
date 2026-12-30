module
public import WordBases.FoldEndsOdd

/-! Even lengths have two mirror candidates. At a tie both share the maximum with the two-site vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m : ℕ}

theorem even_halves (d : ℕ) : lower (2*d+2)=d ∧ higher (2*d+2)=d+1 := by
  unfold lower higher
  omega

theorem mirror_ne (d : ℕ) : challenger d (d+1) ≠ challenger (d+1) d := by
  intro h
  have f := congrArg List.head? h
  simp [challenger,shape] at f

theorem even_eq (hz : 0 < z) (low : z ≤ 1/512) (hd : 0 < d)
    (tie : splitValue z (2*d+2)=side z (2*d+2)) :
    challenger d (d+1) ≠ challenger (d+1) d ∧
    challenger d (d+1) ≠ ends (2*d+2) ∧ challenger (d+1) d ≠ ends (2*d+2) ∧
    ∀ v : List ℕ, v.length=2*d+2 →
      (mass z v=peak z (2*d+2) ↔
        v=ends (2*d+2) ∨ v=challenger d (d+1) ∨ v=challenger (d+1) d) := by
  have hn : 3 ≤ 2*d+2 := by omega
  have l := inside_window hz (by linarith) hn tie.le
  refine ⟨mirror_ne d,?_,?_,fun v hv => ?_⟩
  · intro h
    have p := challenger_count hd (by omega : 0 < d+1)
    rw [h,ends_count (by omega)] at p
    omega
  · intro h
    have p := challenger_count (by omega : 0 < d+1) hd
    rw [h,ends_count (by omega)] at p
    omega
  rw [(window_maximum hz low l hn).2 v hv,Winners,tie,(even_halves d).1,(even_halves d).2]
  simp

theorem even_integer (hm : 0 < m) (hd : 0 < d) :
    splitValue (1/(m:ℝ)) (2*d+2)=side (1/(m:ℝ)) (2*d+2) ↔
      (2*m+(d-1))*(2*m+d)=(2*m^2+(2*d+1))*m^2 := by
  have f := integer_equality hm (by omega : 3 ≤ 2*d+2) 1
  simpa only [splitNumerator,sideNumerator,(even_halves d).1,(even_halves d).2,
    show 2*d+2-1=2*d+1 by omega,Nat.add_sub_cancel,Nat.cast_one,one_pow,mul_one,one_mul] using f

theorem even_denominator (hm : 0 < m) (hd : 0 < d)
    (tie : splitValue (1/(m:ℝ)) (2*d+2)=side (1/(m:ℝ)) (2*d+2)) : Even m := by
  have h := (even_integer hm hd).mp tie
  apply Nat.not_odd_iff_even.mp
  intro t
  have p : Odd (2*m^2+(2*d+1)) := ⟨m^2+d,by omega⟩
  have e := p.mul (show Odd (m^2) from t.pow)
  rw [← h,Nat.odd_mul,Nat.odd_iff,Nat.odd_iff] at e
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
