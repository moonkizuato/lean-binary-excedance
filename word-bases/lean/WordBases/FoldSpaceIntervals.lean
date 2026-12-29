module
public import WordBases.FoldSpaceSamples
public import WordBases.FoldSpacePhases

/-! An integer witness with a finer denominator encloses a crossing base and both neighboring weights without rounding. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z y L U : ℝ} {k a b q l : ℕ}

theorem nonneg_rate (hb : 0<b) (hq : 0<q)
    (c : massRight a k l q ≤ massLeft b k l) :
    0 ≤ residue ((a:ℝ)/b) ((l:ℝ)/q) k := by
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0<((b:ℝ)*(q:ℝ)^k)^2)
  rw [scale_rate _ _ _ hb hq]
  exact sub_nonneg.mpr (Nat.cast_le.mpr c)

theorem bracketing (hk : 0<k) (hz : 0<z) (hy : 0<y) (hl : 1<L) (hu : 1<U)
    (left : cross L k < 0) (right : 0 < cross U k)
    (lo : 0 ≤ residue z L k) (hi : residue y U k ≤ 0) :
    L<crossing k ∧ crossing k<U ∧ z<threshold k ∧ threshold k<y := by
  have e : L<crossing k :=
    lt_of_not_ge (fun g => left.not_ge ((cross_nonneg hk hl.le).mpr g))
  have f : crossing k<U :=
    lt_of_not_ge (fun g => right.not_ge ((cross_nonpos hk hu.le).mpr g))
  have r := (base_le hz hk (zero_lt_one.trans hl)).mpr (sub_nonneg.mp lo)
  have s : U ≤ base y k :=
    le_of_not_gt (fun g => (sub_nonpos.mp hi).not_gt ((base_lt hy hk (zero_lt_one.trans hu)).mp g))
  refine ⟨e,f,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · intro g
    have x := (base_order (threshold_spec hk).1 hz hk).mpr g
    rw [base_at hk] at x
    exact e.not_ge (x.trans r)
  intro g
  have x := (base_order hy (threshold_spec hk).1 hk).mpr g
  rw [base_at hk] at x
  exact f.not_ge (s.trans x)

def fine := 1000000000000000000000

structure Switch where
  gap : ℕ
  nextGap : ℕ
  low : ℕ
  high : ℕ
  start : ℕ
  stop : ℕ
  witness : ℕ

def Switch.check (s : Switch) : Bool := decide (
  0<s.gap ∧ s.nextGap=s.gap+1 ∧ 0<s.low ∧ s.high=s.low+1 ∧ s.stop=s.start+1 ∧
  fine<s.witness ∧ s.start*fine ≤ s.witness*scale ∧ (s.witness+1)*scale ≤ s.stop*fine ∧
  crossLeft s.gap s.witness fine < crossRight s.gap s.witness fine ∧
  crossRight s.gap (s.witness+1) fine < crossLeft s.gap (s.witness+1) fine ∧
  massRight s.low s.gap s.witness fine ≤ massLeft scale s.gap s.witness ∧
  massLeft scale s.gap (s.witness+1) ≤ massRight s.high s.gap (s.witness+1) fine)

def Switch.correct (s : Switch) : Prop :=
  (s.low:ℝ)/scale < threshold s.gap ∧ threshold s.gap < (s.high:ℝ)/scale ∧
  (s.start:ℝ)/scale < rho (threshold s.gap) ∧ rho (threshold s.gap) < (s.stop:ℝ)/scale ∧
  ∀ j : ℕ, 0<j → (base (threshold s.gap) j=rho (threshold s.gap) ↔
    j=s.gap ∨ j=s.nextGap)

theorem Switch.sound (s : Switch) (h : s.check=true) : s.correct := by
  rw [Switch.check,decide_eq_true_eq] at h
  obtain ⟨hk,nxt,lo,hi,_,p,a,b,x,y,r,t⟩ := h
  have g : 0<scale := by decide
  have f : 0<fine := by decide
  have fp : (0:ℝ)<fine := Nat.cast_pos.mpr f
  have gp : (0:ℝ)<scale := Nat.cast_pos.mpr g
  have v : 0<s.high := by omega
  have u : 1<(s.witness:ℝ)/fine := (one_lt_div fp).mpr (Nat.cast_lt.mpr p)
  have w : 1<((s.witness+1:ℕ):ℝ)/fine :=
    (one_lt_div fp).mpr (Nat.cast_lt.mpr (by omega))
  obtain ⟨l,e,z₁,z₂⟩ := bracketing hk (div_pos (Nat.cast_pos.mpr lo) gp)
    (div_pos (Nat.cast_pos.mpr v) gp) u w (sign_cross_lo f x) (sign_cross_hi f y)
    (nonneg_rate g f r) (sign_lo g f t)
  unfold Switch.correct
  rw [threshold_rate hk,nxt]
  refine ⟨z₁,z₂,lt_of_le_of_lt ?_ l,lt_of_lt_of_le e ?_,?_⟩
  · rw [div_le_div_iff₀ gp fp]
    exact_mod_cast a
  · rw [div_le_div_iff₀ fp gp]
    exact_mod_cast b
  intro j hj
  rw [← threshold_rate hk]
  exact exactly_two hk hj

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
