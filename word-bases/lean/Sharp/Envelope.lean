module

public import SequenceProofs.RowShape
public import SequenceProofs.GapMinimum

/-! Bounds for the last-coordinate normalization of a binary row.
All comparisons are stated without division. -/
@[expose] public section

namespace Sharp
open SequenceProofs SequenceProofs.Mirror SequenceProofs.RowShape

def S (r i : ℕ) : ℕ := row (2^r-1) i

theorem stirling (r i : ℕ) :
    S r i = Nat.stirlingSecond (r+1) (i+1) := row_mersenne r i

@[simp] theorem S_top (r : ℕ) : S r r = 1 := by
  rw [stirling, Nat.stirlingSecond_self]

@[simp] theorem S_zero (r : ℕ) : S r 0 = 1 := by
  rw [stirling, Nat.stirlingSecond_one_right]

theorem S_pos {r i : ℕ} (hi : i ≤ r) : 0 < S r i :=
  (row_pos_iff _ _).mpr (by rwa [wt_mersenne])

theorem S_next (r i : ℕ) :
    S (r+1) (i+1) = S r i + (i+2) * S r (i+1) := by
  unfold S
  rw [mersenne_succ, row_odd_succ]

/-- The block-splitting estimate, proved here by the Stirling recursion. -/
theorem splitting (r i : ℕ) :
    2*r*S r i ≤ 2*i*S r i + (i+1)*(i+2)*S r (i+1) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    cases i with
    | zero =>
      rw [S_zero, S_next, S_zero]
      have h := ih 0
      rw [S_zero] at h
      omega
    | succ i =>
      rw [S_next, S_next r (i+1)]
      have h := Nat.add_le_add (ih i) (Nat.mul_le_mul_left (i+2) (ih (i+1)))
      calc
        _ = 2*r*S r i + (i+2)*(2*r*S r (i+1)) +
            2*(S r i + (i+2)*S r (i+1)) := by ring
        _ ≤ _ := Nat.add_le_add_right h _
        _ ≤ _ := by
          refine (Nat.le_add_right _ ((i+2)*(i+3)*S r (i+2))).trans ?_
          exact le_of_eq (by ring)

theorem S_even_cost {r i : ℕ} (hi : i < r) :
    (r+1)*S r i < (i+1)*(S r i+(i+2)*S r (i+1)) := by
  have h := splitting r i
  have hh := Nat.mul_lt_mul_of_pos_right hi (S_pos hi.le)
  rw [Nat.mul_add (i+1), ← Nat.mul_assoc (i+1) (i+2), Nat.add_mul, Nat.add_mul i]
  rw [Nat.mul_assoc, Nat.mul_assoc 2 i] at h
  omega

theorem last_one (n : ℕ) :
    row (2*n+1) (wt (2*n+1)) = row n (wt n) := by
  rw [wt_odd, row_odd_succ, row_vanish (Nat.lt_succ_self _), mul_zero, add_zero]

theorem last_zero (n : ℕ) :
    row (2*n) (wt (2*n)) = (wt n+1)*row n (wt n) := by
  rw [wt_even, row_even, row_vanish (Nat.lt_succ_self _), mul_zero, add_zero]

/-- The Stirling row is coordinatewise least after division by the top entry.
Any zero after the leading one gives strictness in every lower coordinate. -/
theorem envelope (n i : ℕ) :
    row n (wt n)*S (wt n) i ≤ row n i ∧
    (n ≠ 2^(wt n)-1 → i < wt n → row n (wt n)*S (wt n) i < row n i) := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp [S]
  | bit b n ih =>
    rcases lt_or_ge i (wt (Nat.bit b n)) with hi|hi
    · cases b with
      | false =>
        rw [Nat.bit_false, wt_even] at hi
        rw [Nat.bit_false, last_zero, wt_even, row_even n i]
        suffices h : (wt n+1)*row n (wt n)*S (wt n) i <
            (i+1)*(row n i+(i+2)*row n (i+1)) from ⟨h.le, fun _ _ => h⟩
        calc
          _ = row n (wt n)*((wt n+1)*S (wt n) i) := by ring
          _ < _ := Nat.mul_lt_mul_of_pos_left (S_even_cost hi)
            ((row_pos_iff _ _).mpr le_rfl)
          _ = (i+1)*(row n (wt n)*S (wt n) i +
              (i+2)*(row n (wt n)*S (wt n) (i+1))) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (ih i).1
            (Nat.mul_le_mul_left _ (ih (i+1)).1))
      | true =>
        rw [Nat.bit_true, wt_odd] at hi
        rw [Nat.bit_true, last_one, wt_odd, mersenne_succ (wt n)]
        cases i with
        | zero =>
          rw [S_zero, row_odd_zero]
          have h := ih 0
          rw [S_zero] at h
          refine ⟨h.1, fun hn _ => h.2 (fun e => hn (congrArg (fun k => 2*k+1) e)) ?_⟩
          exact Tags.wt_pos (by apply Nat.pos_of_ne_zero; intro hz; subst n; simp at hn)
        | succ i =>
          rw [S_next, row_odd_succ, Nat.mul_add, Nat.mul_left_comm _ (i+2)]
          exact ⟨Nat.add_le_add (ih i).1 (Nat.mul_le_mul_left _ (ih (i+1)).1),
            fun hn _ => Nat.add_lt_add_of_lt_of_le ((ih i).2 (fun e => hn (congrArg (fun k => 2*k+1) e)) (by omega))
              (Nat.mul_le_mul_left _ (ih (i+1)).1)⟩
    · rcases hi.eq_or_lt with h|h
      · subst i
        simp
      · have hz : S (wt (Nat.bit b n)) i = 0 := row_vanish (by rwa [wt_mersenne])
        simp [hz, Nat.not_lt.mpr h.le]

end Sharp
