module
public import WordBases.FoldDiluteLower
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The limiting maximum is a finite envelope on every bounded interval. Index one refers to the endpoint vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def branch (x : ℝ) (r : ℕ) := if r=1 then 2+x else term x r

theorem first (x : ℝ) : branch x 1=2+x := by simp [branch]

theorem later (x : ℝ) (hr : 2 ≤ r) : branch x r=term x r := by
  rw [branch,ite_eq_right (by omega)]

theorem tail_le (hx : 0 ≤ x) (hr : x ≤ r) : term x r ≤ 1 := by
  rcases r with _|r
  · rw [term_zero]
  have hp : (0:ℝ) < ↑(r+1:ℕ) := by positivity
  exact pow_le_one₀ (by positivity) ((div_le_one hp).mpr hr)

theorem relevant (hx : 0 ≤ x) (h : branch x 1 ≤ branch x r) :
    r = 1 ∨ (2 ≤ r ∧ (r:ℝ) < x) := by
  rw [first,branch] at h
  by_cases p : r=1
  · exact Or.inl p
  rw [ite_eq_right p] at h
  have q : 2 ≤ r := by
    by_contra! f
    have : r=0 := by omega
    rw [this,term_zero] at h
    linarith
  exact Or.inr ⟨q,lt_of_not_ge (fun bad => by linarith [tail_le hx bad])⟩

theorem finite_top (hx : 0 ≤ x) :
    ∃ r : ℕ, ∀ k : ℕ, branch x k ≤ branch x r := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have u : 1 ∈ range (m+2) := mem_range.mpr (by omega)
  obtain ⟨r,_,best⟩ := exists_max_image _ (branch x) ⟨1,u⟩
  refine ⟨r,fun k => ?_⟩
  rcases le_total (branch x k) (branch x 1) with a|a
  · exact a.trans (best 1 u)
  rcases relevant hx a with h|⟨_,h⟩
  · subst k
    exact best 1 u
  have q : k<m := by exact_mod_cast h.trans hm
  exact best k (mem_range.mpr (by omega))

def envelope (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then branch x (finite_top hx).choose else 0

theorem envelope_spec (hx : 0 ≤ x) :
    (∀ k : ℕ, branch x k ≤ envelope x) ∧ ∃ r : ℕ, branch x r = envelope x := by
  rw [envelope,dite_eq_left hx]
  exact ⟨(finite_top hx).choose_spec,_,rfl⟩

theorem envelope_formula (hx : 0 ≤ x) :
    2+x ≤ envelope x ∧
    (∀ k : ℕ, 2 ≤ k → (x/k)^k ≤ envelope x) ∧
    (envelope x=2+x ∨ ∃ r : ℕ, 2 ≤ r ∧ (r:ℝ) < x ∧ envelope x=(x/r)^r) := by
  obtain ⟨top,r,e⟩ := envelope_spec hx
  refine ⟨first x ▸ top 1,fun k hk => ?_,?_⟩
  · exact (later x hk).symm.le.trans (top k)
  rcases relevant hx ((top 1).trans e.ge) with p|⟨hr,p⟩
  · subst r
    exact Or.inl (e.symm.trans (first x))
  exact Or.inr ⟨r,hr,p,e.symm.trans (later x hr)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
