module
public import WordBases.FoldEndsFractions

/-! Recovering a Pell parameter from any odd-length tie at a reciprocal weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

theorem odd_integer (hm : 0 < m) (hd : 0 < d) :
    splitValue (1/(m:ℝ)) (2*d+1)=side (1/(m:ℝ)) (2*d+1) ↔
      (2*m+(d-1))^2=(2*m^2+2*d)*m^2 := by
  have f := integer_equality hm (by omega : 3 ≤ 2*d+1) 1
  simpa only [splitNumerator,sideNumerator,(odd_halves d).1,(odd_halves d).2,
    Nat.add_sub_cancel,Nat.cast_one,one_pow,mul_one,one_mul,sq (2*m+(d-1))] using f

theorem recover_square (hm : 0 < m) (hd : 0 < d)
    (h : (2*m+(d-1))^2=(2*m^2+2*d)*m^2) :
    ∃ r : ℕ, d=(m-1)^2+r ∧ r^2=m^2*(m^2+2*(m-1)^2) := by
  have h₁ : m^2 ≤ 2*m+(d-1) := by
    by_contra! e
    have t := Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)
    nlinarith [Nat.zero_le (m^4),Nat.zero_le (d*m^2)]
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le h₁
  have k : d=(m-1)^2+r := by
    have g : m= (m-1)+1 := by omega
    have e : d= (d-1)+1 := by omega
    nlinarith [congrArg (fun q => q^2) g]
  refine ⟨r,k,?_⟩
  rw [f,k] at h
  nlinarith only [h]

theorem recover_pell (hm : 512 ≤ m) (hd : 0 < d)
    (tie : splitValue (1/(m:ℝ)) (2*d+1)=side (1/(m:ℝ)) (2*d+1)) :
    ∃ u, Pell m u ∧ d=radius m u := by
  have p : 0 < m := by omega
  obtain ⟨r,g,h⟩ := recover_square p hd ((odd_integer p hd).mp tie)
  have e : m ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [h];exact dvd_mul_right ..)
  obtain ⟨u,rfl⟩ := e
  rw [mul_pow] at h
  have v := Nat.eq_of_mul_eq_mul_left (pow_pos p 2) h
  have k : m=(m-1)+1 := by omega
  exact ⟨u,⟨hm,by nlinarith [congrArg (fun q => q^2) k]⟩,g⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
