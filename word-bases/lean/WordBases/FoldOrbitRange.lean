module
public import WordBases.FoldOrbitMonotone

/-! Every intermediate coordinate occurs at exactly one weight, with elementary bounds requiring no topology imports. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem between (p : Zone n x) (q : Zone n y) (a : x ≤ z) (b : z ≤ y) :
    Zone n z := by
  have e : 2 ≤ n := by have := p.len;omega
  refine ⟨p.pos.trans_le a,b.trans q.low,?_,?_⟩
  · rcases a.eq_or_lt with rfl|g
    · exact p.left
    exact p.left.trans (scaled_mono e p.pos g).le
  rcases b.eq_or_lt with rfl|g
  · exact q.right
  exact (scaled_mono e (p.pos.trans_le a) g).le.trans q.right

theorem cut_bound (p : Zone n x) (q : Zone n y) (a : x ≤ u) (b : u ≤ v) (c : v ≤ y) :
    cut n v-cut n u ≤ (1/x^2)*(v-u) := by
  rcases b.eq_or_lt with rfl|e
  · simp
  have i := between p q a (e.le.trans c)
  have j := between p q (a.trans e.le) c
  have k : 1/u-1/v=(1/(u*v))*(v-u) := by
    have l := i.pos
    have m := j.pos
    field_simp
  have t := one_div_le_one_div_of_le (pow_pos p.pos 2)
    (show x^2 ≤ u*v by rw [sq];exact mul_le_mul a (a.trans e.le) p.pos.le i.pos.le)
  linarith only [(cut_change i j e).2,k,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr e.le),
    one_div_lt_one_div_of_lt i.pos e]

theorem cut_between (p : Zone n x) (q : Zone n y) (e : x < y)
    (l : cut n x < u) (r : u < cut n y) :
    ∃ z, x < z ∧ z < y ∧ cut n z=u := by
  let f := fun t : ℝ => cut n (x+t)-u
  have a : f 0 < 0 := by simpa [f] using sub_neg.mpr l
  have b : 0 < f (y-x) := by simpa [f] using sub_pos.mpr r
  have d (s t : ℝ) (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ y-x) :
      f t-f s ≤ (1/x^2)*(t-s) := by
    have k := cut_bound (u := x+s) (v := x+t) p q
      (by linarith only [hs]) (by linarith only [h]) (by linarith only [ht])
    unfold f
    linarith only [k]
  obtain ⟨t,h,g,w⟩ := zero_between (one_div_pos.mpr (pow_pos p.pos 2)) (sub_pos.mpr e) a b d
  exact ⟨x+t,by linarith,by linarith,sub_eq_zero.mp w⟩

theorem cut_inj (p : Zone n x) (q : Zone n y) (e : cut n x=cut n y) : x=y := by
  rcases lt_trichotomy x y with g|g|g
  · exact ((cut_strict p q g).ne e).elim
  · exact g
  exact ((cut_strict q p g).ne e.symm).elim

theorem cut_order (p : Zone n x) (q : Zone n y) (e : cut n x < cut n y) : x < y := by
  rcases lt_trichotomy x y with g|g|g
  · exact g
  · exact (e.ne (by rw [g])).elim
  exact (e.asymm (cut_strict q p g)).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
