module
public import WordBases.Persistence

/-! Rational test points for exponential growth. The finite-size lower
bound retains the full count at its starting position. -/
@[expose] public section
namespace WordBases.Pieces
variable {j L p q t : ℕ}

private theorem lower_arithmetic (x a b c n t p q : ℕ)
    (test : p^3 ≤ p^2*q+p*q^2+t*q^3)
    (ha : p^n*x ≤ q^n*p^2*a)
    (hb : p^(n+1)*x ≤ q^(n+1)*p^2*b)
    (hc : p^(n+2)*x ≤ q^(n+2)*p^2*c) :
    p^(n+3)*x ≤ q^(n+3)*p^2*(c+b+a*t) := by
  calc
    _ = p^n*x*p^3 := by ring
    _ ≤ p^n*x*(p^2*q+p*q^2+t*q^3) := Nat.mul_le_mul_left _ test
    _ = p^(n+2)*x*q + p^(n+1)*x*q^2 + p^n*x*(t*q^3) := by ring
    _ ≤ q^(n+2)*p^2*c*q + q^(n+1)*p^2*b*q^2 + q^n*p^2*a*(t*q^3) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
        (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ ha)
    _ = _ := by ring

theorem lower_growth (start : 4≤j) (hp : 1≤p) (hq : 1≤q)
    (test : p^3 ≤ p^2*q+p*q^2+t*q^3)
    (n : ℕ) (room : j+n≤L) (tail : ∀ i<n, t≤choices (j+i) L) :
    p^n*(visible j L).ncard ≤ q^n*p^2*(visible (j+n) L).ncard := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n≤2
    · refine Nat.mul_le_mul ?_ (visible_extend start (by omega) room)
      exact (Nat.pow_le_pow_right hp small).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hq n))
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have prev (r : ℕ) (hr : r<k+3) := ih r hr (by omega)
      (fun i hi => tail i (hi.trans hr))
    rw [← add_assoc j k 3,visible_rec (j:=j+k) (by omega) (L:=L) (by omega)]
    refine le_trans (lower_arithmetic _ _ _ _ k t p q test (prev k (by omega))
      (prev (k+1) (by omega)) (prev (k+2) (by omega))) ?_
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (tail k (by omega))) _)

theorem one_catalogue (start : 2≤j) (extra : t≤choices j L)
    (hp : 1≤p) (hq : 1≤q) (test : p^3 ≤ p^2*q+p*q^2+t*q^3)
    (n : ℕ) :
    p^n ≤ q^n*p^2*(visible (j+2+L+n) (j+2+L+n+5)).ncard := by
  let M := j+2+L+n+5
  have tail (i : ℕ) (hi : i<n) : t≤choices (j+2+i) M :=
    by
      rw [add_assoc j 2 i]
      exact extra.trans (choices_persist j L (2+i) (M:=M) (by unfold M; omega))
  calc
    _ ≤ p^n*(visible (j+2) M).ncard :=
      Nat.le_mul_of_pos_right _ (visible_positive (by omega) (by unfold M; omega))
    _ ≤ q^n*p^2*(visible (j+2+n) M).ncard :=
      lower_growth (j:=j+2) (L:=M) (by omega) hp hq test n (by unfold M; omega) tail
    _ ≤ _ := Nat.mul_le_mul_left _ (visible_extend (j:=j+2+n) (k:=j+2+L+n) (L:=M) (by omega) (by omega) (by unfold M;omega))

end WordBases.Pieces
