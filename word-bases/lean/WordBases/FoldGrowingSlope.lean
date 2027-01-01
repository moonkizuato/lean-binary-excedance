module
public import WordBases.FoldGrowingSpacing

/-! At every adjacent pair the same positive factor controls the gap and both branch values, including the exceptional first pair. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem common_factor (hr : 0 < r) (hx : 0 < x) (hC : 8 ≤ C)
    (e : x ≤ C) (a : junction r ≤ C) :
    ∃ D : ℝ, 0 < D ∧ branch x (r+1)-branch x r=D*(x-junction r) ∧
      branch x r ≤ C*D ∧ branch x (r+1) ≤ C*D := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with h|h
  · subst r
    have q₀ := small_junction.1
    have d : 0 < (x+junction 1-4)/4 := by linarith only [hx,q₀]
    refine ⟨_,d,initial_identity x,?_,?_⟩
    · rw [first]
      linarith only [mul_le_mul_of_nonneg_right hC d.le,hx,q₀]
    rw [later _ (le_refl 2),term]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right e d.le,
      mul_le_mul_of_nonneg_left (by linarith only [q₀] : (4:ℝ) ≤ junction 1) hx.le]
  let d := x^r/(↑(r+1:ℕ):ℝ)^(r+1)
  have h₀ : 0 < d := by unfold d; positivity
  have id₀ := power_identity h x
  have v : branch x (r+1)=x*d := by
    rw [later _ (by omega : 2 ≤ r+1),term,div_pow,pow_succ' x]
    unfold d
    ring
  change branch x (r+1)-branch x r=d*(x-junction r) at id₀
  have g : branch x r=junction r*d := by linarith only [id₀,v]
  exact ⟨d,h₀,id₀,g.le.trans (mul_le_mul_of_nonneg_right a h₀.le),
    v.le.trans (mul_le_mul_of_nonneg_right e h₀.le)⟩

theorem Light.branch_test (p : Light n z) (hn : 2 ≤ n) (w₀ : Wins n z k) (r : ℕ) :
    (1-17*z)*branch (scaled n z) r ≤ branch (scaled n z) k := by
  have v : 0 ≤ 1-17*z := by linarith only [p.low]
  have h := (envelope_spec (scaled_nonneg (by omega : 1 ≤ n) z)).1 r
  exact (mul_le_mul_of_nonneg_left h v).trans (p.near hn w₀)

theorem Light.pair_test (p : Light n z) (hn : 2 ≤ n) (w₀ : Wins n z k)
    (hr : 0 < r) (hC : 8 ≤ C) (e : scaled n z ≤ C) (a : junction r ≤ C) :
    (k ≤ r → scaled n z-junction r ≤ 17*z*C) ∧
    (r < k → junction r-scaled n z ≤ 17*z*C) := by
  have l : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < scaled n z := mul_pos (by linarith only [l]) (pow_pos p.pos _)
  obtain ⟨D₀,d,g,q₀,v⟩ := common_factor hr hx hC e a
  have hk : 0 < k := by
    obtain ⟨ls,f,u₀,c₀⟩ := w₀
    have := winner_min p.pos hn f u₀
    omega
  have sz : 0 ≤ 17*z*C := by
    have := p.pos
    have : 0 < C := by linarith only [hC]
    positivity
  constructor
  · intro b₀
    rcases le_or_gt (scaled n z) (junction r) with h|h
    · exact (sub_nonpos.mpr h).trans sz
    have j₀ : branch (scaled n z) k ≤ branch (scaled n z) r := by
      rcases eq_or_lt_of_le b₀ with rfl|b₀
      · exact le_rfl
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      exact (climb hx hk ((junction_lt (by omega : 0 < m)).trans h) (by omega)).le
    apply le_of_mul_le_mul_left _ d
    linarith only [g,(p.branch_test hn w₀ (r+1)).trans j₀,
      mul_le_mul_of_nonneg_left v p.pos.le]
  intro b₀
  rcases le_or_gt (junction r) (scaled n z) with h|h
  · exact (sub_nonpos.mpr h).trans sz
  have j₀ : branch (scaled n z) k ≤ branch (scaled n z) (r+1) := by
    rcases eq_or_lt_of_le (show r+1 ≤ k by omega) with v₀|v₀
    · rw [v₀]
    exact (decline hx (by omega) (h.trans (junction_lt hr)) v₀).le
  apply le_of_mul_le_mul_left _ d
  linarith only [g,(p.branch_test hn w₀ r).trans j₀,
    mul_le_mul_of_nonneg_left q₀ p.pos.le]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
