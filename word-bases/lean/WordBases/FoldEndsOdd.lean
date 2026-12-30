module
public import WordBases.FoldEndsDescent

/-! Classification of all rational odd-length ties in the small-weight range. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

def Both (z : ℝ) (d : ℕ) :=
  mass z (ends (2*d+1))=peak z (2*d+1) ∧
    mass z (challenger d d)=peak z (2*d+1)

theorem Tie.both (t : Tie z d) (p : 0 < d) : Both z d := by
  have h := t.2.1
  exact ⟨(h _ (ends_length (by omega))).mpr (Or.inl rfl),
    (h _ ((challenger_length p p).trans (by omega))).mpr (Or.inr rfl)⟩

theorem Both.eq (h : Both z d) (hz : 0 < z) (hd : 0 < d) :
    splitValue z (2*d+1)=side z (2*d+1) := by
  have k := h.2.trans h.1.symm
  rw [ends_mass z (by omega),challenger_mass z hd hd,mul_assoc] at k
  rw [splitValue,(odd_halves d).1,(odd_halves d).2]
  exact mul_left_cancel₀ (pow_ne_zero _ hz.ne') k

theorem odd_classification (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    (low : (a:ℝ)/b ≤ 1/512) (hd : 0 < d) :
    Both (a/(b:ℝ)) d ↔
      a=1 ∧ ∃ k, b=(parameters k).1 ∧ d=radius (parameters k).1 (parameters k).2 := by
  constructor
  · intro t
    have e := t.eq (by positivity) hd
    have g := numerator_one ha hb (by omega : 3 ≤ 2*d+1) h e
    subst a
    rw [Nat.cast_one] at e low
    have f : (0:ℝ) < b := by positivity
    have l : 512 ≤ b := by
      exact_mod_cast (one_div_le_one_div f (by norm_num)).mp low
    obtain ⟨u,p,r⟩ := recover_pell l hd e
    obtain ⟨k,q⟩ := p.reaches
    exact ⟨rfl,k,by rw [q],by rw [q];exact r⟩
  rintro ⟨rfl,k,rfl,rfl⟩
  rw [Nat.cast_one]
  exact (parameters_spec k).2.tie.both hd

theorem first_tie : Tie (1/1231) 4136161 := by
  have h := initial_pell.tie
  norm_num [radius] at h
  exact h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
