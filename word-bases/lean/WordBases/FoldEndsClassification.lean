module
public import WordBases.FoldEndsTransition

/-! Rational and real transition weights at fixed length. The even rational case retains an integer test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem odd_crossing (hd : 1429155 ≤ 2*d+1) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    (a:ℝ)/b=crossing (2*d+1) ↔
      a=1 ∧ ∃ k, b=(parameters k).1 ∧ d=radius (parameters k).1 (parameters k).2 := by
  have p : 0 < d := by omega
  constructor
  · intro e
    obtain ⟨_,l,_⟩ := crossing_spec hd
    apply (odd_classification ha hb h (e.trans_le l.le) p).mp
    rw [e,Both]
    have g := (at_crossing hd).2
    refine ⟨(g _ (ends_length (by omega))).mpr (Or.inl rfl),?_⟩
    apply (g _ ((challenger_length p p).trans (by omega))).mpr
    rw [(odd_halves d).1,(odd_halves d).2]
    exact Or.inr (Or.inl rfl)
  rintro ⟨rfl,k,rfl,rfl⟩
  rw [Nat.cast_one]
  have c := (parameters_spec k).2
  exact (crossing_unique hd c.weight.1).mp ((c.tie.both p).eq c.weight.1 p)

theorem even_crossing (hd : 1429155 ≤ 2*d+2) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    (a:ℝ)/b=crossing (2*d+2) ↔
      a=1 ∧ Even b ∧ (2*b+(d-1))*(2*b+d)=(2*b^2+(2*d+1))*b^2 := by
  have p : 0 < d := by omega
  rw [← crossing_unique hd (by positivity : (0:ℝ)<a/b)]
  constructor
  · intro e
    have t := numerator_one ha hb (by omega : 3 ≤ 2*d+2) h e
    subst a
    rw [Nat.cast_one] at e
    exact ⟨rfl,even_denominator hb p e,(even_integer hb p).mp e⟩
  rintro ⟨rfl,_,f⟩
  rw [Nat.cast_one]
  exact (even_integer hb p).mpr f

theorem even_real_ties (hd : 1429155 ≤ 2*d+2) :
    ∃ z : ℝ, 0 < z ∧ z < 1/512 ∧
    challenger d (d+1) ≠ challenger (d+1) d ∧
    challenger d (d+1) ≠ ends (2*d+2) ∧ challenger (d+1) d ≠ ends (2*d+2) ∧
    ∀ v : List ℕ, v.length=2*d+2 →
      (mass z v=peak z (2*d+2) ↔
        v=ends (2*d+2) ∨ v=challenger d (d+1) ∨ v=challenger (d+1) d) := by
  obtain ⟨z,h,l,e⟩ := fixed_tie hd
  exact ⟨z,h,l,even_eq h l.le (by omega) e⟩

theorem explicit_crossing : crossing 8272323=1/1231 := by
  have h : 1429155 ≤ 2*4136161+1 := by decide
  have g := first_tie.both (by decide)
  exact ((crossing_unique h (by norm_num : (0:ℝ) < 1/1231)).mp
    (g.eq (by norm_num) (by decide))).symm

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
