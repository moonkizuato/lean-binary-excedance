module
public import WordBases.FoldAdvanceCredit
public import WordBases.FoldAdvanceResidual

/-! A shifted bound with a rank-dependent error for every suffix and every choice of the initial credit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem credit_next (p : Light n z) (ih : Credit n z r) : Credit n z (r+1) := by
  intro i j s w ls C hw g f c₀ hc limit
  have a₀ := contribution p.pos
  have f₀ : Plain n z 1 z r := (strip_bound p a₀ r).1
  have f₁ : Plain n z 1 z (r+1) := (strip_bound p a₀ (r+1)).1
  have hx := distance_nonneg z (by omega : i < n)
  have hX := distance_nonneg z (by omega : j < n)
  have hy : 0 ≤ ((i-j:ℕ):ℝ)*z^2 := by positivity
  have m₀ := f₁.twice p (by omega : j < i+1) f c₀ (s+w)
  have m₁ := f₁.cap p (by omega : i < i+1) f c₀ (s+w)
  rcases le_or_gt ((slots z s j i+debt z s j i/4)*strip 1 z (i+1) i (s+w) ls)
    (3/8*roof (SparseEnds.distance z n j)) with low|big
  · have b₀ := (f₁.twice p (by omega : i < i+1) f c₀ (s+w)).trans (both_caps z g (by omega))
    exact smaller p hX hc limit (a₀.single_le hw g.le s ls) m₀ b₀ low _
  rw [shift_distance z n g] at big ⊢
  obtain ⟨good,d,q₀⟩ := meaningful hx hy (slots_nn ..) (debt_nn ..) (slots_debt ..)
    (a₀.strip_nn ..) m₁ big
  have A₀ : 0 < #(core s j i) := by
    by_contra! bad
    rw [slots,Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at good
    exact good.false
  obtain ⟨l,b,ys,hb,dy,rfl⟩ := extract c₀
  let k := i+1+l
  have a : i < k := by unfold k; omega
  have f₂ : k+1+ys.length=n := by
    simp only [List.length_append,List.length_replicate,List.length_cons] at f
    unfold k
    omega
  rw [strip_skip] at q₀ ⊢
  have v := f₀.twice p (by omega : i < k+1) f₂ dy (s+w+b)
  have C₀ := p.must_fill hx (a₀.single_le hb a.le (s+w) ys) v q₀
  have x₀ := f₀.twice p (by omega : k < k+1) f₂ dy (s+w+b)
  have x₁ := f₀.cap p (by omega : j < k+1) f₂ dy (s+w+b)
  rw [shift_distance z n g] at x₁
  have x₂ := x₀.trans (both_caps z a (by omega))
  have S₀ := a₀.pair hw hb g (show i+1+l=k from rfl) A₀ C₀ ys
  have S₁ := paired p hx d hc (debt_nn ..) (debt_nn z (s+w) i k)
    (slots_debt z s j i) q₀ x₂ (a₀.strip_nn ..) x₁
  have S₂ := ih (s:=s+w) hb a f₂ dy (le_refl 0)
    (by have := p.pos; positivity)
  rw [add_zero,add_zero] at S₂
  exact (add_le_add S₀ le_rfl).trans (S₁.trans
    ((add_le_add (mul_le_mul_of_nonneg_left S₂ (add_nonneg hy hc)) le_rfl).trans
      (append_credit p.pos hx hy hc _)))

theorem credit_bound (p : Light n z) (r : ℕ) : Credit n z r := by
  induction r with
  | zero => exact last_credit p.pos n
  | succ r ih => exact credit_next p ih

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
