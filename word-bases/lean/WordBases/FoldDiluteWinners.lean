module
public import WordBases.FoldDiluteIntervals

/-! No limiting value has more than two maximizing indices. Exactly two adjacent indices occur at each crossing. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem junction_exact (hr : 0 < r) (k : ℕ) :
    branch (junction r) k=envelope (junction r) ↔ k=r ∨ k=r+1 := by
  rw [zones (junction_pos hr).le]
  constructor
  · rintro ⟨hk,h,p⟩
    have a : r ≤ k := le_of_not_gt (fun q => p.not_gt (junction_mono hk q))
    have b : k ≤ r+1 := by
      by_contra! u
      exact (h.resolve_left (by omega)).not_gt (junction_mono hr (by omega))
    omega
  rintro (rfl|rfl)
  · refine ⟨hr,?_,le_rfl⟩
    by_cases t : k=1
    · exact Or.inl t
    exact Or.inr (junction_mono (by omega) (by omega)).le
  exact ⟨by omega,Or.inr (by simp),(junction_lt hr).le⟩

def Interior (x : ℝ) (r : ℕ) : Prop :=
  0 < r ∧ (r=1 ∨ junction (r-1) < x) ∧ x < junction r

theorem interior_exact (hx : 0 ≤ x) (a : Interior x r) (k : ℕ) :
    branch x k=envelope x ↔ k=r := by
  obtain ⟨hr,l,h⟩ := a
  rw [zones hx]
  constructor
  · rintro ⟨hk,f,g⟩
    rcases lt_trichotomy k r with p|p|p
    · have u := l.resolve_left (by omega)
      rcases eq_or_lt_of_le (show k ≤ r-1 by omega) with q|q
      · rw [q] at g
        exact (u.not_ge g).elim
      exact (u.not_ge (g.trans (junction_mono hk q).le)).elim
    · exact p
    have u := f.resolve_left (by omega)
    rcases eq_or_lt_of_le (show r ≤ k-1 by omega) with q|q
    · rw [q] at h
      exact (h.not_ge u).elim
    exact (h.not_ge ((junction_mono hr q).le.trans u)).elim
  rintro rfl
  exact ⟨hr,l.imp_right le_of_lt,h.le⟩

theorem branches_exhaust (hx : 0 ≤ x) :
    (∃ r : ℕ, Interior x r) ∨ ∃ r : ℕ, 0 < r ∧ x=junction r := by
  obtain ⟨r,e⟩ := (envelope_spec hx).2
  obtain ⟨hr,l,h⟩ := top_zone hx e
  rcases lt_or_eq_of_le h with t|t
  · rcases l with f|f
    · exact Or.inl ⟨r,hr,Or.inl f,t⟩
    rcases lt_or_eq_of_le f with q|q
    · exact Or.inl ⟨r,hr,Or.inr q,t⟩
    by_cases g : r=1
    · exact Or.inl ⟨r,hr,Or.inl g,t⟩
    exact Or.inr ⟨r-1,by omega,q.symm⟩
  exact Or.inr ⟨r,hr,t⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
