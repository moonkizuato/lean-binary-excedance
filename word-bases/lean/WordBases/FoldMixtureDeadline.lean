module
public import WordBases.FoldMixtureThirty

/-! A period of forty-six still works one length before the thirtieth rise ends. Thus the first horizon excluding every shorter period is exact. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem agreement :
    (∀ k : Fin 68, periodic 46 directions k.val=directions k.val) ∧ directions 68=false := by
  decide

theorem before_last : count3 675580127=68 := by
  have a := count_at_offset (by decide : 67500 ≤ 67529) (by decide : 0 < 2)
    (by decide : 2 ≤ runLength 67529)
  have b : fullCount 67529=66 := (index_address 29).trans (show address 29=66 by decide)
  rw [show beginCell 67529+2=675580127 by decide,b] at a
  exact a

theorem early_table (h : 675000001 ≤ n) (e : n < 675580128) :
    chosen (periodic 46 directions) follow n=count3 n := by
  have d : count3 n ≤ 68 := (count3_mono (by omega : n ≤ 675580127)).trans_eq before_last
  have a (k : ℕ) (v : k < 68) : periodic 46 directions k=directions k := agreement.1 ⟨k,v⟩
  apply apply_rule _ h
  · intro p
    obtain ⟨m,t,g⟩ := high_label h p
    have b := (directions_iff _).mpr ⟨m,t,g.symm⟩
    have w : count3 n ≠ 68 := by
      intro c
      rw [c,agreement.2] at b
      exact Bool.noConfusion b
    rwa [a _ (by omega)]
  intro q
  obtain ⟨m,k,t,g,b,c⟩ := low_label h q
  exact ⟨k,g,(a _ (by omega)).trans (between_false t b c)⟩

theorem period_threshold (M : ℕ) :
    (∀ k : ℕ, 0 < k → k < 62 → ¬ Attains k M) ↔ 675580128 ≤ M := by
  refine ⟨?_,fun h _ p q => short_obstruction h p q⟩
  intro b
  by_contra! h
  exact b 46 (by decide) (by decide)
    ⟨directions,follow,fun _ a e => early_table a (e.trans_lt h),rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
