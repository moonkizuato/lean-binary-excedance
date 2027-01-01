module
public import WordBases.FoldGrowingReserve

/-! Two suffix bounds at each rank, with and without a reserve on the first link. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def Plain (n : ℕ) (z α t : ℝ) (r : ℕ) : Prop :=
  ∀ {i j s : ℕ} {ls : List ℕ}, j < i → i+ls.length=n → occupied ls=r →
    strip α t i j s ls ≤ target z (SparseEnds.distance z n j) r

def Held (n : ℕ) (z α t : ℝ) (r : ℕ) : Prop :=
  ∀ {i j s w : ℕ} {ls : List ℕ}, 0 < w → j < i → i+1+ls.length=n → occupied ls=r →
    strip α t i j s (w::ls) + debt z s j i / 4 * strip α t (i+1) i (s+w) ls ≤
      target z (SparseEnds.distance z n j) (r+1)

theorem Plain.cap (h : Plain n z α t r) (p : Light n z) (g : j < i)
    (f : i+ls.length=n) (c₀ : occupied ls=r) (s : ℕ) :
    strip α t i j s ls ≤ 9/8*roof (SparseEnds.distance z n j) :=
  (h g f c₀).trans (p.target_le (distance_nonneg z (by omega)) (below_scaled ..) r)

theorem Plain.twice (h : Plain n z α t r) (p : Light n z) (g : j < i)
    (f : i+ls.length=n) (c₀ : occupied ls=r) (s : ℕ) :
    strip α t i j s ls ≤ 2*roof (SparseEnds.distance z n j) :=
  (h.cap p g f c₀ s).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (roof_pos (distance_nonneg z (by omega))).le)

theorem Held.drop (a₀ : Lift z α t) (h : Held n z α t r) : Plain n z α t (r+1) := by
  intro i j s ls g f c₀
  obtain ⟨l,w,ys,hw,u₀,rfl⟩ := extract c₀
  rw [strip_skip]
  simp only [List.length_append,List.length_replicate,List.length_cons] at f
  have a := h (i:=i+l) (s:=s) hw (show j < i+l by omega) (by omega) u₀
  exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg (debt_nn ..) (by norm_num))
    (a₀.strip_nn ..))).trans a

theorem strip_empty (c₀ : occupied ls=0) (α t : ℝ) (i j s : ℕ) :
    strip α t i j s ls ≤ 1 := by
  rw [strip,stamp,c₀,mul_zero,pow_zero,one_mul]
  exact empty_bound c₀ t i _

theorem plain_zero (p : Light n z) (α t : ℝ) : Plain n z α t 0 := by
  intro i j s ls g f c₀
  have h := distance_nonneg z (by omega : j < n)
  have v := roof_pos h
  have u₀ := p.pos
  exact (strip_empty c₀ α t i j s).trans ((term_zero _).ge.trans
    ((le_max_left ..).trans (le_add_of_nonneg_right
      (mul_nonneg (show 0 ≤ allowance z _ by unfold allowance; positivity) v.le))))

theorem held_zero (a₀ : Lift z α t) (n : ℕ) : Held n z α t 0 := by
  intro i j s w ls hw g f c₀
  have d := distance_nonneg z (by omega : i < n)
  have h := distance_nonneg z (by omega : j < n)
  have u₀ := a₀.single_le hw g.le s ls
  have a := strip_empty c₀ α t (i+1) i (s+w)
  have b₀ := strip_empty c₀ α t (i+1) j (s+w)
  have c₁ := slots_debt z s j i
  have c₂ := shift_distance z n g
  have e := mul_le_mul (allowance_min h z) (roof_one h) zero_le_one
    (by linarith only [allowance_min h z,a₀.zp])
  unfold target
  refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
  rw [term_one]
  linarith only [e,c₂,c₁,d,u₀,mul_le_mul_of_nonneg_left b₀ a₀.zp.le,
    mul_le_mul_of_nonneg_left a (slots_nn z s j i),
    mul_le_mul_of_nonneg_left a (debt_nn z s j i),debt_nn z s j i]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
