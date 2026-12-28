module
public import WordBases.Rates

/-! The exponential threshold seen on the moving cap m+5 is exactly
the one detected by all finite three-row catalogues. -/
@[expose] public section
namespace WordBases.Pieces
variable {p q m : ℕ}

theorem dominates (hp : 1≤p) (hq : 1≤q) (fail : ¬ LocalBound p q) (K : ℕ) :
    ∃ N : ℕ, ∀ m≥N, p^m*K < q^m*(visible m (m+5)).ncard := by
  unfold LocalBound at fail
  push Not at fail
  obtain ⟨j,start,L,extra⟩ := fail
  obtain ⟨a,b,ha,hb,greater,test⟩ := higher_test hq extra
  let r := j+2+L
  let M := a^2*p^r*K*(p*b)
  refine ⟨r+M,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ : ∃ n, m=r+n := ⟨m-r,by omega⟩
  have big := beats_all (Nat.mul_pos hp hb) greater (a^2*p^r*K) n
    (show M≤n by omega)
  have low : a^n ≤ b^n*a^2*(visible (r+n) (r+n+5)).ncard :=
    one_catalogue start le_rfl ha hb test n
  apply lt_of_not_ge
  intro high
  refine (not_le.mpr big) ?_
  calc
    _ = a^n*q^n := mul_pow a q n
    _ ≤ b^n*a^2*(visible (r+n) (r+n+5)).ncard*q^(r+n) :=
      Nat.mul_le_mul low (Nat.pow_le_pow_right hq (by omega))
    _ = b^n*a^2*(q^(r+n)*(visible (r+n) (r+n+5)).ncard) := by ring
    _ ≤ b^n*a^2*(p^(r+n)*K) := Nat.mul_le_mul_left _ high
    _ = _ := by rw [pow_add,mul_pow];ring

theorem local_of_diagonal (hp : 1≤p) (hq : 1≤q)
    (bound : DiagonalBound p q) : LocalBound p q := by
  obtain ⟨K,h⟩ := bound
  by_contra fail
  obtain ⟨N,g⟩ := dominates hp hq fail K
  exact (not_le.mpr (g (N+2) (by omega))) (h _ (by omega))

theorem threshold (four : (bases 4).Finite) (hp : q≤p) (hq : 1≤q) :
    DiagonalBound p q ↔ LocalBound p q :=
  ⟨local_of_diagonal (hq.trans hp) hq,diagonal_of_local four hp⟩

theorem four_scale (L : ℕ) :
    3^(4+L+2)*(visible 4 L).ncard ≤ 3^8*(visible (4+L+2) (4+L+2+5)).ncard := by
  have low := lower_growth (j:=4) (L:=4+L+7) (t:=15) (p:=3) (q:=1)
    le_rfl (by decide) le_rfl (by decide) L (by omega)
    (fun i hi => choices_lower _ _ (by omega) (by omega))
  simp only [one_pow,one_mul] at low
  have more := visible_extend (j:=4+L) (k:=4+L+2) (L:=4+L+7)
    (by omega) (by omega) (by omega)
  calc
    _ = 3^6*(3^L*(visible 4 L).ncard) := by ring
    _ ≤ 3^6*(3^L*(visible 4 (4+L+7)).ncard) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (visible_mono _ (by omega)))
    _ ≤ 3^6*(3^2*(visible (4+L+2) (4+L+7)).ncard) :=
      Nat.mul_le_mul_left _ (low.trans (Nat.mul_le_mul_left _ more))
    _ = _ := by ring

theorem four_of_three (bound : DiagonalBound 3 1) : (bases 4).Finite := by
  obtain ⟨K,h⟩ := bound
  apply finite_of_upto (N:=3^8*K)
  intro L
  have high := h (4+L+2) (by omega)
  rw [one_pow,one_mul] at high
  rw [← four_upto]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<(3:ℕ)) (4+L+2))
  exact (four_scale L).trans ((Nat.mul_le_mul_left _ high).trans_eq (by ring))

theorem cube_threshold :
    (∃ K : ℕ, ∀ m≥2, (visible m (m+5)).ncard ≤ 3^m*K) ↔
    (bases 4).Finite ∧ (∀ j≥2, ∀ L, choices j L ≤ 15) := by
  have eq : LocalBound 3 1 ↔ ∀ j≥2, ∀ L, choices j L ≤ 15 := by
    unfold LocalBound
    simp only [one_pow,mul_one]
    constructor
    · intro f j hj L
      have := f j hj L
      omega
    · intro f j hj L
      have := f j hj L
      omega
  have result : DiagonalBound 3 1 ↔ (bases 4).Finite ∧ LocalBound 3 1 :=
    ⟨fun h => ⟨four_of_three h,local_of_diagonal (by decide) le_rfl h⟩,
      fun h => diagonal_of_local h.1 (by decide) h.2⟩
  simpa only [DiagonalBound,one_pow,one_mul,eq] using result

end WordBases.Pieces
