module
public import WordBases.FoldGrowingSlope

/-! A sample half a unit away from every junction isolates its limiting rank. Simultaneous winners locate the actual junction more precisely. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Light.isolate (p : Light n z) (hn : 2 ≤ n) (hr : 0 < r) (hC : 8 ≤ C)
    (a : junction r ≤ C) (t₀ : 34*z*C < 1)
    (l₀ : r=1 ∨ junction (r-1)+1/2 ≤ scaled n z)
    (u₀ : scaled n z+1/2 ≤ junction r) : Only n z r := by
  intro ls f g
  have m₀ := winner_min p.pos hn f g
  let k := occupied ls-1
  have e : occupied ls=k+1 := by unfold k; omega
  have w₀ : Wins n z k := ⟨ls,f,g,e⟩
  have cx : scaled n z ≤ C := by linarith only [u₀,a]
  rcases lt_trichotomy r k with h|h|h
  · linarith only [u₀,t₀,(p.pair_test hn w₀ hr hC cx a).2 h]
  · rw [h,e]
  have v : 0 < r-1 := by omega
  have b₀ := (junction_mono v (by omega : r-1 < r)).le.trans a
  linarith only [l₀.resolve_left (by omega),t₀,(p.pair_test hn w₀ v hC cx b₀).1 (by omega)]

theorem Light.location (p : Light n z) (hn : 2 ≤ n) (s₀ : Switch n r z)
    (hr : 0 < r) (hC : 8 ≤ C) (e : scaled n z ≤ C) (a : junction r ≤ C) :
    |scaled n z-junction r| ≤ 17*z*C := by
  have u₀ := (p.pair_test hn s₀.left hr hC e a).1 le_rfl
  have l₀ := (p.pair_test hn s₀.right hr hC e a).2 (Nat.lt_succ_self _)
  exact abs_le.mpr ⟨by linarith only [l₀],u₀⟩

theorem lower_gap (hr : 0 < r) : r=1 ∨ junction (r-1)+1/2 ≤ junction r-1/2 := by
  by_cases h : r=1
  · exact Or.inl h
  have v := junction_gap (by omega : 0 < r-1)
  rw [Nat.sub_add_cancel hr] at v
  exact Or.inr (by linarith only [v])

theorem upper_gap (hr : 0 < r) :
    junction r+1/2+1/2 ≤ junction (r+1) := by linarith only [junction_gap hr]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
