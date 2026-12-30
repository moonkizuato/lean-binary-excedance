module
public import WordBases.FoldDiluteDominance

/-! Every positive integer indexes an interval of dominance. The origin has only the two-site branch. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def Zone (x : ℝ) (r : ℕ) : Prop :=
  0 < r ∧ (r=1 ∨ junction (r-1) ≤ x) ∧ x ≤ junction r

theorem top_zone (hx : 0 ≤ x) (e : branch x r=envelope x) : Zone x r := by
  have p := (envelope_spec hx).1
  have a := relevant hx ((p 1).trans e.ge)
  have hr : 0 < r := by rcases a with f|⟨f,_⟩ <;> omega
  refine ⟨hr,?_,?_⟩
  · rcases a with f|⟨f,g⟩
    · exact Or.inl f
    right
    have py : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) g
    by_contra! u
    have q := better_left py (by omega : 0 < r-1) u
    rw [Nat.sub_add_cancel hr,e] at q
    exact q.not_ge (p _)
  by_contra! u
  have q := better_right ((junction_pos hr).trans u) hr u
  rw [e] at q
  exact q.not_ge (p _)

theorem zone_top (hx : 0 ≤ x) (e : Zone x r) : branch x r=envelope x := by
  obtain ⟨best,k,h⟩ := envelope_spec hx
  have b := relevant hx ((best 1).trans h.ge)
  have hk : 0 < k := by rcases b with f|⟨f,_⟩ <;> omega
  obtain ⟨hr,l,t⟩ := e
  refine le_antisymm (best _) (h.ge.trans ?_)
  rcases hx.eq_or_lt with q|q
  · have g : k=1 := b.resolve_right (fun ⟨_,w⟩ => by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have f : r=1 := by
      by_contra! ne
      linarith only [q,l.resolve_left ne,junction_pos (by omega : 0 < r-1)]
    rw [g,f]
  rcases lt_trichotomy r k with a|a|a
  · exact (outside_right q hr t a).1
  · exact (congrArg (branch x) a.symm).le
  have u := outside_left q hk (l.resolve_left (by omega)) (by omega)
  rw [Nat.sub_add_cancel hr] at u
  exact u.1

theorem zones (hx : 0 ≤ x) (r : ℕ) :
    branch x r=envelope x ↔ 0 < r ∧ (r=1 ∨ junction (r-1) ≤ x) ∧ x ≤ junction r :=
  ⟨top_zone hx,zone_top hx⟩

theorem first_zone (hx : 0 ≤ x) :
    2+x=envelope x ↔ x ≤ 2+2*root 2 3 := by
  rw [← first, zones hx,junction_one]
  simp

theorem later_zone (hx : 0 ≤ x) (hr : 2 ≤ r) :
    (x/(r:ℝ))^r=envelope x ↔ junction (r-1) ≤ x ∧ x ≤ junction r := by
  change term x r = _ ↔ _
  rw [← later x hr, zones hx]
  simp [show 0 < r by omega,show r ≠ 1 by omega]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
