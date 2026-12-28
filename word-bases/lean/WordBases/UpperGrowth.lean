module
public import WordBases.AllShort

/-! Uniform upper bounds at rational test points. Only the two
leading coefficients and a finite collection of four words enter. -/
@[expose] public section
namespace WordBases.Pieces
variable {j m L p q : ℕ}

def LocalBound (p q : ℕ) : Prop :=
  ∀ j≥2, ∀ L, p^2*q+p*q^2+choices j L*q^3 ≤ p^3

def DiagonalBound (p q : ℕ) : Prop :=
  ∃ K : ℕ, ∀ m≥2, q^m*(visible m (m+5)).ncard ≤ p^m*K

private theorem upper_arithmetic (a b c n t p q K : ℕ)
    (test : p^2*q+p*q^2+t*q^3 ≤ p^3)
    (ha : q^n*a ≤ p^n*K)
    (hb : q^(n+1)*b ≤ p^(n+1)*K)
    (hc : q^(n+2)*c ≤ p^(n+2)*K) :
    q^(n+3)*(c+b+a*t) ≤ p^(n+3)*K := by
  calc
    _ = q^(n+2)*c*q + q^(n+1)*b*q^2 + q^n*a*(t*q^3) := by ring
    _ ≤ p^(n+2)*K*q + p^(n+1)*K*q^2 + p^n*K*(t*q^3) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
        (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ ha)
    _ = p^n*K*(p^2*q+p*q^2+t*q^3) := by ring
    _ ≤ p^n*K*p^3 := Nat.mul_le_mul_left _ test
    _ = _ := by ring

theorem upper_growth (four : (bases 4).Finite) (hp : q≤p)
    (test : LocalBound p q) (size : 2≤m) (room : m+5≤L) :
    q^m*(visible m L).ncard ≤ p^m*(16+(bases 4).ncard) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : m≤4
    · refine Nat.mul_le_mul (Nat.pow_le_pow_left hp m) ?_
      rcases (show m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl
      · rw [exact_two room];omega
      · rw [exact_three room];omega
      · rw [four_upto]
        exact (Set.ncard_le_ncard (s:=upto (bases 4) L) (fun _ h => h.1) four).trans (Nat.le_add_left _ _)
    obtain ⟨n,rfl⟩ : ∃ n, m=n+5 := ⟨m-5,by omega⟩
    rw [exact_step n L (by omega)]
    exact upper_arithmetic _ _ _ (n+2) _ p q _ (test (n+2) (by omega) L)
      (ih (n+2) (by omega) (by omega) (by omega))
      (ih (n+3) (by omega) (by omega) (by omega))
      (ih (n+4) (by omega) (by omega) (by omega))

theorem diagonal_of_local (four : (bases 4).Finite) (hp : q≤p)
    (test : LocalBound p q) : DiagonalBound p q :=
  ⟨16+(bases 4).ncard, fun _ hm => upper_growth four hp test hm le_rfl⟩

theorem finite_of_local (four : (bases 4).Finite) (hp : q≤p) (hq : 1≤q)
    (test : LocalBound p q) (size : 2≤m) :
    (allShort m).Finite := by
  apply finite_of_upto (N:=p^m*(16+(bases 4).ncard))
  intro L
  rw [← visible_upto]
  refine (visible_mono m (Nat.le_add_right L (m+5))).trans ?_
  exact (Nat.le_mul_of_pos_left _ (pow_pos hq m)).trans
    (upper_growth four hp test size (by omega))

end WordBases.Pieces
