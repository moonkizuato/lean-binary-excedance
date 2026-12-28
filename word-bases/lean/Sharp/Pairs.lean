module

public import Sharp.Attainment

/-! Specialization to two inputs with no assumptions on the word lengths. -/
@[expose] public section

namespace Sharp
open SequenceProofs SequenceProofs.Mirror Matrix

def pair (x y : ℕ) : Fin 2 → ℕ := ![x,y]

theorem G_pair (x y : ℕ) : G (pair x y) = gapDet x y := by
  rw [G,det_fin_two]
  change (a329369 (splice x x) : ℤ) * a329369 (splice y y) -
    a329369 (splice x y) * a329369 (splice y x) = _
  rw [splice_comm y x,gapDet,pow_two]

theorem pair_weight (x y : ℕ) : MaxWeight (pair x y) (max (wt x) (wt y)) := by
  constructor
  · intro i
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (wt x) (wt y) with h|h
    · exact ⟨1,(max_eq_right h).symm⟩
    exact ⟨0,(max_eq_left h).symm⟩

theorem pair_lower {x y : ℕ} (h : x ≠ y) :
    (minimum 2 (max (wt x) (wt y)) : ℤ) ≤ gapDet x y := by
  have hg : 0 < G (pair x y) := by
    rw [G_pair, gapDet]
    have ht := splice_strict h
    have lt : a329369 (splice x y)^2 < a329369 (splice x x) * a329369 (splice y y) :=
      by omega
    exact sub_pos.mpr (by exact_mod_cast lt)
  rw [← G_pair]
  exact sharp_bound (pair_weight x y) hg

theorem pair_witness {r : ℕ} (hr : 1 ≤ r) :
    gapDet 0 (2^r-1) = (minimum 2 r : ℤ) := by
  have h : pair 0 (2^r-1) = exampleFamily 1 r := by
    funext i
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl | rfl
    · change 0 = exampleFamily 1 r (Fin.castSucc (0 : Fin 1))
      simp [exampleFamily,ones]
    · exact (family_top 1 r).symm
  rw [← G_pair, h]
  exact family_value hr

theorem pair_count {r : ℕ} (hr : 1 ≤ r) :
    (minimum 2 r : ℤ) =
      (a329369 (splice (2^r-1) (2^r-1)) : ℤ) - 1 := by
  have hi (i : ℕ) : a329369 (splice 0 (2^i-1)) = 1 := by
    rw [splice_comm, splice_eq _ 0 (le_refl _), pairing_zero]
    exact S_zero i
  have hz : a329369 (splice 0 0) = 1 := by simpa using hi 0
  rw [← pair_witness hr, gapDet, hz, hi, Nat.cast_one, one_pow, one_mul]

theorem pair_equality {x y r : ℕ} (hr : 2 ≤ r) (hw : max (wt x) (wt y) = r) :
    gapDet x y = minimum 2 r ↔
      (x = 0 ∧ y = 2^r-1) ∨ (y = 0 ∧ x = 2^r-1) := by
  have hw' : MaxWeight (pair x y) r := hw ▸ pair_weight x y
  constructor
  · intro he
    rw [← G_pair] at he
    obtain ⟨a,ha,hunit⟩ := (equality_above hw' hr).mp he
    have hz : ∀ b, b ≠ a → pair x y b = 0 := by
      intro b hb
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hb
      have h := hunit.1 i
      unfold removeAt at h
      by_contra hn
      have hp := Tags.wt_pos (Nat.pos_of_ne_zero hn)
      omega
    have h : a=0 ∨ a=1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) a
    rcases h with rfl|rfl
    · exact Or.inr ⟨hz 1 (by decide),ha⟩
    exact Or.inl ⟨hz 0 (by decide),ha⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact pair_witness (by omega)
    · rw [gap_comm]
      exact pair_witness (by omega)

end Sharp
