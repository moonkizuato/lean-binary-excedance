module
public import WordBases.FoldEndsRectangle

/-! Equality among three-site vectors forces both marks to the endpoints and fixes the outer digits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {l h u : ℕ}

theorem frame_top (hz : 0 < z) (ha : 0 < a) (g : a ≤ i)
    (e : frame z k a = rate z i) : a=i ∧ k=0 := by
  have f : a=i := by
    rcases eq_or_lt_of_le g with r|r
    · exact r
    exact False.elim ((lt_of_le_of_lt (frame_le hz ha k) (rate_strict hz r)).ne e)
  subst a
  refine ⟨rfl,?_⟩
  by_contra bad
  exact (frame_lt hz ha (by omega : 0 < k)).ne e

theorem table_top (hz : 0 < z) (low : z ≤ 1/32) (ha : 0 < a) (hb : 0 < b)
    (p : 6/5 * (rate z i + rate z j) ≤ B) (q : rate z i * rate z j ≤ B)
    (winner : z^2*B ≤ table z l k i j a b) :
    a=i ∧ b=j ∧ l=0 ∧ k=0 ∧ rate z i * rate z j=B := by
  have t : ¬(i < a ∨ j < b) := fun c => (table_short hz low ha hb c p q l k).not_ge winner
  have f : a ≤ i := by omega
  have g : b ≤ j := by omega
  rw [table_factor z l k f g,mul_assoc] at winner
  have e := (mul_le_mul_iff_right₀ (pow_pos hz 2)).mp winner
  have p₁ := (frame_le hz ha l).trans (rate_le hz f)
  have p₂ := (frame_le hz hb k).trans (rate_le hz g)
  have r₁ := rate_pos hz (by omega : 0 < i)
  have r₂ := rate_pos hz (by omega : 0 < j)
  have f₁ : frame z l a=rate z i := by
    refine le_antisymm p₁ ?_
    apply (mul_le_mul_iff_left₀ r₂).mp
    exact (q.trans e).trans (mul_le_mul_of_nonneg_left p₂ (frame_nn hz l a))
  have f₂ : frame z k b=rate z j := by
    rw [f₁] at e
    exact le_antisymm p₂ ((mul_le_mul_iff_right₀ r₁).mp (q.trans e))
  obtain ⟨s,c⟩ := frame_top hz ha f f₁
  obtain ⟨t,d⟩ := frame_top hz hb g f₂
  rw [f₁,f₂] at e
  exact ⟨s,t,c,d,le_antisymm q e⟩

theorem shape_top (hz : 0 < z) (low : z ≤ 1/32) (window : Window z n)
    (ha : 0 < a) (hw : 0 < w) (hb : 0 < b) (left : l+1+u=i) (right : h+1+k=j)
    (g : i+1+j=n) (sum : a+w+b=n+n)
    (p : side z n ≤ B) (q : rate z i * rate z j ≤ B)
    (winner : z^2*B ≤ mass z (shape l a u w h b k)) :
    shape l a u w h b k = challenger i j ∧ rate z i * rate z j=B := by
  rw [table_eq z ha hw hb left right (by omega)] at winner
  obtain ⟨c,d,e,f,r⟩ := table_top hz low ha hb ((window.rates low g).trans p) q winner
  refine ⟨?_,r⟩
  rw [challenger,show u=i-1 by omega,show h=j-1 by omega,show w=i+1+j+1 by omega,c,d,e,f]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
