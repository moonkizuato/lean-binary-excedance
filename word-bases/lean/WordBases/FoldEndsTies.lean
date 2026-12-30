module
public import WordBases.FoldEndsPell

/-! Exactly two maximizers at infinitely many rational weights tending to zero. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

theorem Pell.weight (h : Pell m u) : (0:ℝ)<1/m ∧ (1:ℝ)/m ≤ 1/512 := by
  have f : (512:ℝ) ≤ m := by exact_mod_cast h.1
  have e : (0:ℝ)<m := by linarith
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) f⟩

theorem Pell.identity (h : Pell m u) :
    ((radius m u:ℝ)*(1/(m:ℝ))^2-offset (1/m))^2=1+2*offset (1/(m:ℝ)) := by
  have g := h.1
  have h' : (u:ℝ)^2+4*m=3*(m:ℝ)^2+2 := by exact_mod_cast h.2
  have a : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [radius,offset,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  field_simp
  linarith only [congrArg (fun x => x*(m:ℝ)^2) h',h']

def Tie (z : ℝ) (d : ℕ) : Prop :=
  challenger d d ≠ ends (2*d+1) ∧
  (∀ v : List ℕ, v.length=2*d+1 →
    (mass z v=peak z (2*d+1) ↔ v=ends (2*d+1) ∨ v=challenger d d)) ∧
  (∀ n : ℕ, 3 ≤ n → n < 2*d+1 →
    ∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n)) ∧
  ∀ n : ℕ, 2*d+1 < n → mass z (ends n) < peak z n

theorem Pell.tie (h : Pell m u) : Tie (1/(m:ℝ)) (radius m u) := by
  obtain ⟨hz,low⟩ := h.weight
  have d := h.radius_pos
  have hn : 3 ≤ 2*radius m u+1 := by omega
  obtain ⟨f,r,w⟩ := odd_tie hz low d h.identity
  refine ⟨r,w,fun _ g e => before hz low g e ((optimal_iff hz low hn).mpr f.le),?_⟩
  exact fun _ e => candidate_beats hz (by omega) (afterwards hz hn f.ge e)

theorem infinite_ties (N : ℕ) :
    ∃ m d : ℕ, N < m ∧ N < d ∧ Tie (1/(m:ℝ)) d := by
  obtain ⟨g,h⟩ := parameters_spec N
  refine ⟨_,_,by omega,?_,h.tie⟩
  have p : N < (parameters N).1-1 := by omega
  have q : N < ((parameters N).1-1)^2 := lt_of_lt_of_le p (by nlinarith)
  exact lt_of_lt_of_le q (Nat.le_add_right ..)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
