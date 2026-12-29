module
public import WordBases.FoldSpaceSchur

/-! A polynomial certificate for a candidate exponential rate. No eigenvalues or real square roots are needed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r : ℕ}

structure Rate (z B : K) : Prop where
  pos : 0 < z
  one : 1 ≤ B
  step : ∀ k : ℕ, 0 < k → (k : K)*z^2*B^k+2*z^2 ≤ (B^k)^2

theorem Rate.base (h : Rate z B) : 0 < B := lt_of_lt_of_le zero_lt_one h.one

omit [IsStrictOrderedRing K] in
theorem Rate.at_one (h : Rate z B) : z^2*B+2*z^2 ≤ B^2 := by
  simpa using h.step 1 (by decide)

theorem Rate.twice (h : Rate z B) (low : z ≤ 1) : 2*z^2 ≤ B := by
  have t : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ h.pos.le low 2
  by_contra! ne
  have a : B<2 := by linarith
  nlinarith only [h.at_one,mul_lt_mul_of_pos_right ne h.base,
    mul_le_mul_of_nonneg_right a.le (sq_nonneg z)]

theorem Rate.slack (h : Rate z B) (hw : 2 ≤ w) : 0 < B^w-2*z^2 := by
  have q := pow_le_pow_right₀ h.one hw
  have s := mul_pos (pow_pos h.pos 2) h.base
  linarith only [q,s,h.at_one]

theorem quadratic_pair {A C L R : K} (hL : 0≤L) (hR : 0≤R)
    (a : 0≤A) (c : 0≤C)
    (ha : L*z^2*A+2*z^2 ≤ A^2) (hc : R*z^2*C+2*z^2 ≤ C^2) :
    L*z^2*(R*z^2*(A*C)) ≤ (A*C-2*z^2)^2 := by
  have l := mul_nonneg (mul_nonneg hL (sq_nonneg z)) a
  have r := mul_nonneg (mul_nonneg hR (sq_nonneg z)) c
  calc
    _ = (L*z^2*A)*(R*z^2*C) := by ring
    _ ≤ (A^2-2*z^2)*(C^2-2*z^2) :=
      mul_le_mul (le_sub_iff_add_le.mpr ha) (le_sub_iff_add_le.mpr hc) r
        (l.trans (le_sub_iff_add_le.mpr ha))
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg z) (sq_nonneg (A-C))]

def core (n : ℕ) (z u v : K) := (n : K)*z^2*u+2*z*v

theorem Rate.weights (h : Rate z B) (low : z≤1) (hw : 0<w)
    (dims : l=0 ∧ r=0 ∨ 0<l ∧ 0<r ∧ l+r=w) :
    ∃ u v : K, 0<u ∧ 0<v ∧
      core l z (core r z u v) (z*u) ≤ B^w*u ∧ z*core r z u v ≤ B^w*v := by
  rcases dims with ⟨rfl,rfl⟩ | ⟨hl,hr,rfl⟩
  · have e : 2*z^2 ≤ B^w := (h.twice low).trans (le_self_pow₀ h.one hw.ne')
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_,?_⟩ <;> simp only [core,Nat.cast_zero] <;>
      linarith only [e]
  · let P := B^(l+r)
    have pos := h.pos
    have hδ := h.slack (w:=l+r) (by omega)
    have a := quadratic_pair (Nat.cast_nonneg l) (Nat.cast_nonneg r)
      (pow_nonneg h.base.le l) (pow_nonneg h.base.le r) (h.step l hl) (h.step r hr)
    rw [← pow_add] at a
    refine ⟨P-2*z^2, z*r*z^2, hδ, ?_, ?_, ?_⟩
    · exact mul_pos (mul_pos pos (Nat.cast_pos.mpr hr)) (pow_pos pos 2)
    · unfold core P
      linarith only [a]
    · unfold core P
      exact le_of_eq (by ring)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
