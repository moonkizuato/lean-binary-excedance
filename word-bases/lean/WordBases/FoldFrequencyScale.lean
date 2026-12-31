module
public import WordBases.FoldFrequencyExtrema

/-! The cell index is within three of the square-root scale. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def radius (n : ℕ) := root 2 (16*(n:ℝ)/27)
def normalized (n : ℕ) := (delta n:ℝ)/radius n

theorem large (h : startN ≤ n) : 675000001 ≤ n := h

theorem radius_spec (h : startN ≤ n) :
    0 < radius n ∧ 27*radius n^2=16*(n:ℝ) := by
  have a : (675000001:ℝ) ≤ n := by exact_mod_cast large h
  obtain ⟨p,q⟩ := root_spec (by decide : 0 < 2)
    (show 0 < 16*(n:ℝ)/27 by linarith only [a])
  exact ⟨p,by unfold radius;rw [q];ring⟩

theorem radius_bounds (h : startN ≤ n) (e : nominalWidth n+1=d) :
    radius n < (d:ℝ) ∧ (d:ℝ) < radius n+3 := by
  obtain ⟨a,b⟩ := scale_bounds h e
  obtain ⟨r,s⟩ := radius_spec h
  have v : (20002:ℝ) ≤ d := by exact_mod_cast (show 20002 ≤ d by have := width_min h;omega)
  have a' : 27*(d:ℝ)^2+101 < 16*(n:ℝ)+111*d := by exact_mod_cast a
  have b' : 16*(n:ℝ)+57*d ≤ 27*(d:ℝ)^2+17 := by exact_mod_cast b
  constructor
  · by_contra! f
    nlinarith only [s,v,b',f]
  by_contra! f
  nlinarith only [s,v,a',r,f,mul_nonneg (sub_nonneg.mpr f) r.le]

theorem cell_square (h : startN ≤ n) (e : nominalWidth n+1=d) :
    d^2 ≤ n ∧ 16*n ≤ 27*d^2 := by
  have t : 20002 ≤ d := by have := width_min h;omega
  have g := Nat.mul_le_mul_right d t
  have := scale_bounds h e
  constructor <;> nlinarith only [t,g,this.1,this.2]

theorem radius_grows (x : ℝ) : ∃ N : ℕ, startN ≤ N ∧ ∀ n, N ≤ n → x < radius n := by
  obtain ⟨k,t⟩ := exists_nat_gt (27*x^2)
  refine ⟨max startN k,le_max_left ..,?_⟩
  intro n g
  obtain ⟨p,q⟩ := radius_spec (show startN ≤ n by omega)
  have r : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  by_contra! f
  nlinarith only [t,r,p,q,f]

theorem normalized_bounds (h : startN ≤ n) :
    35*radius n ≤ (delta n:ℝ)+74 ∧ (delta n:ℝ) ≤ 57*radius n+415 := by
  obtain ⟨a,b⟩ := envelope h
  obtain ⟨c,d⟩ := radius_bounds h rfl
  have f : 35*((nominalWidth n+1:ℕ):ℝ) ≤ (delta n:ℝ)+74 := by exact_mod_cast a
  have g : (delta n:ℝ) ≤ 57*((nominalWidth n+1:ℕ):ℝ)+244 := by exact_mod_cast b
  constructor <;> linarith only [c,d,f,g]

theorem normalized_window (h : startN ≤ n) :
    35-74/radius n ≤ normalized n ∧ normalized n ≤ 57+415/radius n := by
  have p := (radius_spec h).1
  have b := normalized_bounds h
  unfold normalized
  constructor <;> field_simp <;> linarith only [b.1,b.2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
