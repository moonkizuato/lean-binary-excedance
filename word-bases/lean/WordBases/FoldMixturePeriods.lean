module
public import WordBases.FoldMixtureObstruction

/-! After an explicit finite horizon depending on the period, an optimal periodic tie policy exists exactly for multiples of sixty-two. Refitting the path for each horizon does not help. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem six_address (j : ℕ) : fullCount (67500+27*j+2+1)-1=62*j+6 := by
  rw [show 67500+27*j+2+1=67500+27*j+3 by omega,full_index _ (by decide : 3 < 27),
    show subtotal 3=7 by decide]
  omega

theorem thirty_one_address (j : ℕ) : fullCount (67500+27*j+13+1)-1=62*j+31 := by
  rw [show 67500+27*j+13+1=67500+27*j+14 by omega,full_index _ (by decide : 14 < 27),
    show subtotal 14=32 by decide]
  omega

def horizon (k : ℕ) := endBlock (67513+27*(k/2))

theorem period_criterion (s : horizon k ≤ M) : Attains k M ↔ 62 ∣ k := by
  refine ⟨?_,fun d => multiple_fits d M⟩
  rintro ⟨table,f,q,v⟩
  by_contra b
  obtain ⟨j,e,d⟩ := conflict_number b
  unfold horizon at s
  rcases d with d|d
  · rw [← six_address] at d
    exact pattern_conflict (by omega) ((stops_order (by omega)).trans s) d q v.le
  rw [← thirty_one_address] at d
  exact pattern_conflict (by omega) ((stops_order (by omega)).trans s) d q v.le

theorem every_prefix (k : ℕ) :
    (∀ M : ℕ, 675000001 ≤ M → Attains k M) ↔ 62 ∣ k := by
  refine ⟨fun q => (period_criterion le_rfl).mp (q (horizon k) ?_),fun d M _ => multiple_fits d M⟩
  exact (begin_bound (by omega : 67500 ≤ 67513+27*(k/2))).trans (begin_before _).le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
