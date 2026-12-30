module
public import WordBases.FoldEndsUpper

/-! The unique light-weight maximum for all lengths satisfying the explicit inequality. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem sparse (hz : 0 < z) (hn : 2 ≤ n) (g : v.length=n) (p : occupied v ≤ 2) :
    mass z v ≤ mass z (ends n) ∧ (mass z v = mass z (ends n) ↔ v=ends n) := by
  rw [ends_mass z hn]
  have h := upper hz hn g (Or.inr p)
  exact ⟨h.1,h.2,fun e => e.symm ▸ ends_mass z hn⟩

theorem classify (hz : 0 < z) (hn : 2 ≤ n) (small : Light z n ∨ n=2) :
    peak z n=z^2*side z n ∧
      ∀ v : List ℕ, v.length=n → (mass z v = peak z n ↔ v=ends n) := by
  obtain ⟨_,h,⟨u,g,e⟩⟩ := peak_spec hz n
  have b (w : List ℕ) (l : w.length=n) :=
    upper hz hn l (small.imp_right (fun c => (occupied_le w).trans (by omega)))
  have f : peak z n=z^2*side z n := by
    apply le_antisymm
    · rw [← e]
      exact (b u g).1
    rw [← ends_mass z hn]
    exact h _ (ends_length hn)
  refine ⟨f,fun w l => ?_⟩
  rw [f]
  exact ⟨(b w l).2,fun r => by rw [r,ends_mass z hn]⟩

theorem light_maximum (hz : 0 < z) (hn : 2 ≤ n)
    (h : (((n:ℝ)-1)*z^2)^2+8*z^2 < 4) :
    peak z n = 2*z^2 + ((n:ℝ)-1)*z^4 ∧
      ∀ v : List ℕ, v.length=n →
        (mass z v = peak z n ↔ v=n :: (List.replicate (n-2) 0 ++ [n])) := by
  obtain ⟨e,p⟩ := classify hz hn (Or.inl h)
  exact ⟨by rw [e,side]; ring,p⟩

theorem two (hz : 0 < z) :
    peak z 2=2*z^2+z^4 ∧
      ∀ v : List ℕ, v.length=2 → (mass z v = peak z 2 ↔ v=[2,2]) := by
  obtain ⟨e,p⟩ := classify hz (le_refl 2) (Or.inr rfl)
  exact ⟨by rw [e,side];push_cast;ring,p⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
