module
public import WordBases.FoldGrowingTail

/-! The reserve and the distance allowance propagate together, independently of the number of remaining marks. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem held_next (p : Light n z) (a₀ : Lift z α t) (f₀ : Plain n z α t r)
    (h₀ : Held n z α t r) : Held n z α t (r+1) := by
  intro i j s w ls hw g f c₀
  have f₁ : Plain n z α t (r+1) := Held.drop a₀ h₀
  have hx := distance_nonneg z (by omega : i < n)
  have hX := distance_nonneg z (by omega : j < n)
  have hy : 0 ≤ ((i-j:ℕ):ℝ)*z^2 := by positivity
  have m₀ := f₁.twice p (by omega : j < i+1) f c₀ (s+w)
  have m₁ := f₁.cap p (by omega : i < i+1) f c₀ (s+w)
  rcases le_or_gt ((slots z s j i+debt z s j i/4)*strip α t (i+1) i (s+w) ls)
    (3/8*roof (SparseEnds.distance z n j)) with low|big
  · exact (p.small_term hX (a₀.single_le hw g.le s ls) m₀ low).trans (target_half p.pos hX _)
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
  have x₁ := f₀.twice p (by omega : j < k+1) f₂ dy (s+w+b)
  rw [shift_distance z n g] at x₁
  have h₂ := roof_mono (distance_nonneg z (by omega : k < n))
    (show SparseEnds.distance z n k ≤ SparseEnds.distance z n i by
      rw [shift_distance z n a]; exact le_add_of_nonneg_right (by positivity))
  have x₂ := x₀.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
  have S₀ := a₀.pair_le hw hb g (show i+1+l=k from rfl) A₀ C₀ ys
  have S₁ := p.absorb_pair hx d (debt_nn ..) (debt_nn z (s+w) i k)
    (slots_debt z s j i) q₀ x₂ (a₀.strip_nn ..) x₁
  have S₂ := h₀ (s:=s+w) hb a f₂ dy
  exact (add_le_add S₀ le_rfl).trans (S₁.trans
    ((add_le_add (mul_le_mul_of_nonneg_left S₂ hy) le_rfl).trans (target_step p.pos hx hy _)))

theorem strip_bound (p : Light n z) (a₀ : Lift z α t) (r : ℕ) :
    Plain n z α t r ∧ Held n z α t r := by
  induction r with
  | zero => exact ⟨plain_zero p α t,held_zero a₀ n⟩
  | succ r ih => exact ⟨Held.drop a₀ ih.2,held_next p a₀ ih.1 ih.2⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
