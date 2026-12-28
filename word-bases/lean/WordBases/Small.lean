module
public import WordBases.Plane
public import WordBases.Coordinates

/-! The two smallest positive arities. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows

theorem one_iff (X : Fin 1 → ℕ) : Sharp.IsUnitFamily X ↔ X 0 = 0 := by
  rw [unit_iff_blocks, Matrix.det_fin_one]
  have e : blockMatrix X 0 0 = 1 := by
    change (B (X 0) 1 : ℤ) = 1
    simp
  rw [e,one_pow,and_iff_left rfl]
  constructor
  · intro h
    by_contra hn
    have := h 0
    have := Tags.wt_pos (Nat.pos_of_ne_zero hn)
    omega
  · intro h i
    rw [Subsingleton.elim i 0,h,wt_zero]
    decide

private theorem adjacent {a b : ℕ} (ha : wt a < 2) (hb : wt b < 2) (e : b = a+1) :
    a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 := by
  by_cases h : a ≤ 1
  · omega
  obtain ⟨i,hi⟩ := light (Nat.le_of_lt_succ ha)
  obtain ⟨j,hj⟩ := light (Nat.le_of_lt_succ hb)
  have u {n k : ℕ} (hx : n = powCode k) (h' : 1 < n) : ∃ r, n = 2*r := by
    cases k with
    | zero => simp [powCode] at hx; omega
    | succ k =>
      cases k with
      | zero => simp [powCode] at hx; omega
      | succ k => exact ⟨_,hx.trans (pow_succ' 2 k)⟩
  obtain ⟨r,hr⟩ := u hi (by omega)
  obtain ⟨s,hs⟩ := u hj (by omega)
  omega

theorem two_iff (X : Fin 2 → ℕ) : Sharp.IsUnitFamily X ↔
    (X 0 = 0 ∧ X 1 = 1) ∨ (X 0 = 1 ∧ X 1 = 2) ∨
    (X 1 = 0 ∧ X 0 = 1) ∨ (X 1 = 1 ∧ X 0 = 2) := by
  rw [unit_iff_blocks, Matrix.det_fin_two]
  simp only [blockMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.zero_add,
    show (1:ℕ)+1 = 2 by rfl, B_one, B_two,
    Nat.cast_one, one_mul, mul_one, sq, Int.mul_eq_one_iff_eq_one_or_neg_one, and_self]
  constructor
  · rintro ⟨h,h'⟩
    have h0 := h 0
    have h1 := h 1
    rcases h' with e|e
    · rcases adjacent h0 h1 (by omega) with u|u
      · exact Or.inl u
      · exact Or.inr (Or.inl u)
    · exact Or.inr (Or.inr (adjacent h1 h0 (by omega)))
  · intro h
    constructor
    · intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with hi|hi <;> rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
        (first | rw [hi,a] | rw [hi,b]) <;> decide +kernel
    · omega

end WordBases
