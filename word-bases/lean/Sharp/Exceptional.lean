module

public import Sharp.Kernel

/-! The pivot of order two and weight two cannot attain the minimum. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

private def δ (A : Family 2) (i j : ℕ) : ℤ := A 0 i*A 1 j - A 0 j*A 1 i

private theorem expansion (A : Family 2) :
    mass A (range 3) = 2*δ A 0 1^2 + 12*δ A 0 2^2 + 24*δ A 1 2^2 := by
  rw [mass, det_fin_two]
  simp only [gram, of_apply, sum_range_succ, sum_range_zero,
    show scale 0 = 1 by decide, show scale 1 = 2 by decide,
    show scale 2 = 12 by decide, δ]
  push_cast
  ring

private theorem plucker (A : Family 2) (a : Fin 2) :
    δ A 0 1 * A a 2 = A a 1 * δ A 0 2 - A a 0 * δ A 1 2 := by
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl <;> unfold δ <;> ring

private theorem nonzero_pivot {A : Family 2} {f : Fin 2 → ℕ} {q : Fin 2}
    (P : Pivot A 2 1 f q) : δ A 1 2 ≠ 0 := by
  obtain ⟨p,hp,hf⟩ := P.hit
  have hq := P.top
  have hd := P.nz
  rw [det_fin_two] at hd
  have hc : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [sub, of_apply, hf, hq, δ] using hd
  · simp only [sub, of_apply, hf, hq] at hd
    exact sub_ne_zero.mpr (sub_ne_zero.mp hd).symm

private theorem first_large {X : Fin 2 → ℕ} {a : Fin 2} (hw : wt (X a) ≤ 2)
    (hx : X a ≠ 3) : rows X a 2 < rows X a 0 := by
  rcases hw.eq_or_lt with h|h
  · have hi := normalized_strict (X:=X) (a:=a) (r:=2) h hx (show 0 < 2 by decide)
    simpa using hi
  · unfold rows
    rw [row_vanish h, Nat.cast_zero]
    exact Int.natCast_pos.mpr (first_pos _)

theorem exceptional {X : Fin 2 → ℕ} {f : Fin 2 → ℕ} {q : Fin 2}
    (hw : ∀ a, wt (X a) ≤ 2) (hg : 0 < G X)
    (P : Pivot (rows X) 2 1 f q) : 30 < G X := by
  let A := rows X
  have hn : δ A 1 2 ≠ 0 := nonzero_pivot P
  have h12 : 1 ≤ δ A 1 2^2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hn)
  have h01 := sq_nonneg (δ A 0 1)
  have h02 := sq_nonneg (δ A 0 2)
  rw [G_eq hw, expansion]
  change 30 < 2*δ A 0 1^2 + 12*δ A 0 2^2 + 24*δ A 1 2^2
  by_cases hz : δ A 0 2 = 0
  · obtain ⟨a,hx⟩ : ∃ a, X a ≠ 3 := by
      by_contra! hall
      exact absurd (rows_injective hg ((hall 0).trans (hall 1).symm)) (by decide)
    have ha : A a 2 < A a 0 := first_large (hw a) hx
    have h2 : 0 ≤ A a 2 := Int.natCast_nonneg _
    have h0 : 0 ≤ A a 0 := Int.natCast_nonneg _
    have eq := congrArg abs (plucker A a)
    rw [hz, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg h2,
      abs_of_nonneg h0] at eq
    have big : 2 ≤ |δ A 0 1| := by
      by_contra! hs
      have hle := mul_le_mul_of_nonneg_right (show |δ A 0 1| ≤ 1 by omega) h2
      have hge := le_mul_of_one_le_right h0 (Int.one_le_abs hn)
      omega
    have hs := pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) big 2
    rw [sq_abs] at hs
    omega
  · have h := sq_pos_of_ne_zero hz
    omega

end Sharp
