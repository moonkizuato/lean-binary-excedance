module
public import WordBases.Threshold

/-! Exact counts at the threshold. A is the total at size four,
including the known 130 sets. -/
@[expose] public section
namespace WordBases.Pieces
variable {A m L : ℕ}

def Ordinary : Prop := ∀ j≥2, ∀ L, choices j L≤15

def modelCount (A : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 16
  | 4 => A
  | n+5 => modelCount A (n+4)+modelCount A (n+3)+15*modelCount A (n+2)

theorem model_zero (m : ℕ) : modelCount 130 m = witnesses m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n+5 =>
      rw [modelCount,witnesses,ih (n+4) (by omega),ih (n+3) (by omega),ih (n+2) (by omega)]

theorem model_exact (size : 2≤m) (room : m+5≤L)
    (four : (visible 4 L).ncard=A)
    (tail : ∀ j≥2, j+3≤m → choices j L≤15) :
    (visible m L).ncard=modelCount A m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => exact exact_two room
    | 3 => exact exact_three room
    | 4 => exact four
    | n+5 =>
      have step (k : ℕ) (h : 2≤k) (g : k<n+5) :=
        ih k g h (by omega) (fun j hj hk => tail j hj (by omega))
      have c := le_antisymm (tail (n+2) (by omega) le_rfl)
        (choices_lower _ _ (by omega) (by omega))
      rw [exact_step n L (by omega),modelCount,c,
        step (n+4) (by omega) (by omega),step (n+3) (by omega) (by omega),
        step (n+2) (by omega) (by omega),mul_comm _ 15]

theorem model_eventual (four : (bases 4).Finite) (tail : Ordinary) :
    ∃ M, ∀ m≥2, ∀ L≥m+5, M≤L → (visible m L).ncard=modelCount (bases 4).ncard m := by
  obtain ⟨M,h⟩ := upto_eventually four
  refine ⟨M,fun m hm L room top => model_exact hm room ?_ (fun j hj _ => tail j hj L)⟩
  rw [four_upto,h L top]

theorem model_total (four : (bases 4).Finite) (tail : Ordinary) (size : 2≤m) :
    (allShort m).Finite ∧ (allShort m).ncard=modelCount (bases 4).ncard m := by
  obtain ⟨M,h⟩ := model_eventual four tail
  exact remove_cap (M:=max M (m+5)) (fun L hL =>
    h m size L ((le_max_right _ _).trans hL) ((le_max_left _ _).trans hL))

theorem ratio_diverges (fail : ¬ ((bases 4).Finite ∧ Ordinary)) (K : ℕ) :
    ∃ N, ∀ m≥N, 3^m*K<(visible m (m+5)).ncard := by
  by_cases fin : (bases 4).Finite
  · have bad : ¬ LocalBound 3 1 := by
      intro localTest
      have h := diagonal_of_local fin (by decide) localTest
      simp only [DiagonalBound,one_pow,one_mul] at h
      exact fail (cube_threshold.mp h)
    simpa only [one_pow,one_mul] using dominates (by decide) le_rfl bad K
  have big : ∃ L, 3^8*K < (visible 4 L).ncard := by
    by_contra! h
    exact fin (finite_of_upto (N:=3^8*K) (fun L => by rw [← four_upto];exact h L))
  obtain ⟨L,hl⟩ := big
  refine ⟨4+L+2,?_⟩
  intro m size
  obtain ⟨n,rfl⟩ : ∃ n, m=4+n+2 := ⟨m-6,by omega⟩
  have lo := hl.trans_le (visible_mono 4 (M:=n) (by omega))
  apply lt_of_not_ge
  intro le
  have h := (four_scale n).trans (Nat.mul_le_mul_left _ le)
  have h' : 3^(4+n+2)*(visible 4 n).ncard ≤ 3^(4+n+2)*(3^8*K) :=
    h.trans_eq (by ring)
  exact (not_le.mpr lo) (Nat.le_of_mul_le_mul_left h' (by positivity))

end WordBases.Pieces
