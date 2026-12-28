module
public import WordBases.Minimum

/-! A comparison at distance eight transfers every exponential threshold
to any schedule of length caps, down to m-1. -/
@[expose] public section
namespace WordBases.Pieces
variable {p q m : ℕ} {f : ℕ → ℕ}

def Along (f : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∃ K : ℕ, ∀ m≥2, q^m*(visible m (f m)).ncard ≤ p^m*K

theorem delay (enough : ∀ i≥2, i≤f i+1) (size : 2≤m) :
    diagonal m ≤ (visible (m+8) (f (m+8))).ncard := by
  have h := enough (m+8) (by omega)
  have grow : (visible m (m+5)).ncard ≤ (visible (m+7) (m+7)).ncard := by
    by_cases b : 4≤m
    · exact (visible_mono m (by omega : m+5≤m+7)).trans
        (visible_extend b (by omega) le_rfl)
    refine le_trans ?_ (visible_extend (j:=4) le_rfl (by omega) le_rfl)
    have k := initial_four.trans (visible_mono 4 (M:=m+7) (by omega))
    rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · rw [exact_two le_rfl];omega
    · rw [exact_three le_rfl];omega
  refine grow.trans ?_
  rw [← shortest (m+3)]
  exact visible_mono _ (by omega)

theorem diagonal_of_along (enough : ∀ i≥2, i≤f i+1) (hq : 1≤q)
    (bound : Along f p q) : DiagonalBound p q := by
  obtain ⟨K,h⟩ := bound
  refine ⟨p^8*K,fun m hm => ?_⟩
  calc
    _ ≤ q^(m+8)*(visible (m+8) (f (m+8))).ncard :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hq (by omega)) (delay enough hm)
    _ ≤ p^(m+8)*K := h _ (by omega)
    _ = _ := by ring

theorem along_of_local (f : ℕ → ℕ) (four : (bases 4).Finite) (hp : q≤p)
    (test : LocalBound p q) : Along f p q := by
  refine ⟨16+(bases 4).ncard,fun m hm => ?_⟩
  exact (Nat.mul_le_mul_left _ (visible_mono m (le_max_left (f m) (m+5)))).trans
    (upper_growth four hp test hm (le_max_right _ _))

theorem along_threshold (enough : ∀ i≥2, i≤f i+1) (four : (bases 4).Finite)
    (hp : q≤p) (hq : 1≤q) :
    Along f p q ↔ LocalBound p q :=
  ⟨fun h => (threshold four hp hq).mp (diagonal_of_along enough hq h),
    along_of_local f four hp⟩

theorem along_three (enough : ∀ i≥2, i≤f i+1) :
    (∃ K : ℕ, ∀ m≥2, (visible m (f m)).ncard ≤ 3^m*K) ↔ (bases 4).Finite ∧ Ordinary := by
  have a : Along f 3 1 ↔ (bases 4).Finite ∧ Ordinary := by
    constructor
    · intro h
      have b := diagonal_of_along enough le_rfl h
      simp only [DiagonalBound,one_pow,one_mul] at b
      exact cube_threshold.mp b
    · intro h
      have b := cube_threshold.mpr h
      have d : DiagonalBound 3 1 := by simpa only [DiagonalBound,one_pow,one_mul] using b
      exact (along_threshold enough h.1 (by decide) le_rfl).mpr
        ((threshold h.1 (by decide) le_rfl).mp d)
  simpa only [Along,one_pow,one_mul] using a

end WordBases.Pieces
