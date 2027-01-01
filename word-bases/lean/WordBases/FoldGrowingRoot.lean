module
public import WordBases.FoldGrowingCubic

/-! Executable integer cube root, with one recursive call on the input stripped of its last three bits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def icbrt (n : ℕ) : ℕ :=
  if _h : n=0 then 0 else
  let a := 2 * icbrt (n/8)
  if (a+1)^3 ≤ n then a+1 else a
termination_by n
decreasing_by omega

theorem icbrt_spec (n : ℕ) : icbrt n ^ 3 ≤ n ∧ n < (icbrt n+1)^3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [icbrt]
    split
    · subst n
      norm_num
    obtain ⟨u₀,v₀⟩ := ih (n/8) (by omega)
    have a : (2*icbrt (n/8))^3 ≤ n := by rw [mul_pow]; omega
    have b₀ : n < (2*icbrt (n/8)+1+1)^3 := by
      rw [show 2*icbrt (n/8)+1+1=2*(icbrt (n/8)+1) by omega,mul_pow]
      omega
    dsimp only
    split <;> omega

theorem le_icbrt : k ≤ icbrt n ↔ k^3 ≤ n := by
  obtain ⟨p,q₀⟩ := icbrt_spec n
  constructor
  · intro a
    exact (Nat.pow_le_pow_left a _).trans p
  intro b₀
  by_contra! h
  exact q₀.not_ge ((Nat.pow_le_pow_left (show icbrt n+1 ≤ k by omega) 3).trans b₀)

theorem icbrt_iff : icbrt n=k ↔ k^3 ≤ n ∧ n < (k+1)^3 := by
  rw [← le_icbrt,← not_le,← le_icbrt]
  omega

def guaranteed (n : ℕ) : ℕ := icbrt (n-1)/32-2

theorem guaranteed_iff (hk : 0 < k) :
    k ≤ guaranteed n ↔ size k ≤ n := by
  unfold guaranteed size
  rw [show k ≤ icbrt (n-1)/32-2 ↔ k+2 ≤ icbrt (n-1)/32 by omega,
    Nat.le_div_iff_mul_le (by decide : 0 < 32),Nat.mul_comm,le_icbrt]
  have p : 0 < (32*(k+2))^3 := by positivity
  omega

theorem guaranteed_segment (hn : 2 ≤ n) : Segment n (guaranteed n) := by
  rcases Nat.eq_zero_or_pos (guaranteed n) with a|a
  · rw [a]
    exact ⟨hn,fun r p e => (p.not_ge e).elim⟩
  exact cubic_segment ((guaranteed_iff a).mp le_rfl)

theorem next_fails (n : ℕ) : n < size (guaranteed n+1) :=
  lt_of_not_ge (fun bad => (Nat.lt_succ_self _).not_ge
    ((guaranteed_iff (by omega : 0 < guaranteed n+1)).mpr bad))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
