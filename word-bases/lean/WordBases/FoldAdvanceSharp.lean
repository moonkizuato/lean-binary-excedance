module
public import WordBases.FoldAdvanceGap

/-! The actual failures, without overcounting near-square cases, have square-root order for any fixed terminal rank of at least two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

variable {M : ℕ}

def failures (k M : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 M).filter fun n => ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧
    size r ≤ n ∧ (betweenSet n r).ncard ≠ 2

theorem failures_mem : n ∈ failures k M ↔ 1 ≤ n ∧ n ≤ M ∧
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧ size r ≤ n ∧ (betweenSet n r).ncard ≠ 2 := by
  classical
  simp only [failures,mem_filter,mem_Icc,and_assoc]

theorem failures_upper (k : ℕ) (e : 0 < M) :
    #(failures k M)^2 ≤ 32400*(k+2)^7*M := by
  have h : failures k M ⊆ missed k M := by
    intro n a
    obtain ⟨_,b,r,hr,t,g,u⟩ := failures_mem.mp a
    exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,t⟩,
      mem_exceptions.mpr ⟨g,b,fun f => u (two_count hr g f)⟩⟩
  exact (Nat.pow_le_pow_left (card_le_card h) 2).trans (missed_sq k e)

theorem failures_lower (hk : 2 ≤ k) (M : ℕ) : count3 M ≤ #(failures k M) := by
  rw [evaluate]
  apply card_le_card
  intro n a
  rw [triples,mem_filter,mem_Icc] at a
  obtain ⟨⟨e,g⟩,u⟩ := a
  exact failures_mem.mpr ⟨by omega,g,2,le_rfl,hk,large_second e,by omega⟩

theorem triples_grow (e : 10^10 ≤ M) : M ≤ count3 M ^ 2 := by
  have b : (10:ℝ)^10 ≤ M := by exact_mod_cast e
  have t : 675000001 ≤ M := by norm_num at e;omega
  have s := (abs_lt.mp (count_estimate t)).1
  have p := forecast_sq (by omega : 2 ≤ M) (by decide : 0 < 2)
  have g := forecast_pos (by omega : 2 ≤ M) (by decide : 0 < 2)
  rw [junction_two] at p
  have h : 62*forecast M 2 ≤ 27*((count3 M:ℝ)+155003) := by linarith only [s]
  have q := pow_le_pow_left₀ (by positivity) h 2
  have l : (M:ℝ) ≤ (count3 M:ℝ)^2 := by
    linarith only [q,b,p,sq_nonneg ((count3 M:ℝ)-155003)]
  exact_mod_cast l

theorem fixed_order (hk : 2 ≤ k) (e : 10^10 ≤ M) :
    M ≤ #(failures k M)^2 ∧ #(failures k M)^2 ≤ 32400*(k+2)^7*M :=
  ⟨(triples_grow e).trans (Nat.pow_le_pow_left (failures_lower hk M) 2),
    failures_upper k (by norm_num at e;omega)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
