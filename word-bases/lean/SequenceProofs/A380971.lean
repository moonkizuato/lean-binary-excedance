module

public import SequenceProofs.SourcePolynomials
public import SequenceProofs.ReferenceStirling
public import SequenceProofs.SecondRange

/-!
# Two corrected identities and exact failure sets for OEIS A380971

The final statements quantify over every array and polynomial family
satisfying the original recurrences. The existence theorem in
SourcePolynomials ensures these hypotheses have actual models.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

open Polynomial

def diagonal (v : ℕ → ℕ → ℤ) (n : ℕ) : ℤ := v n (wt n)

/-- Adding one to the reference weight corrects the first formula.
Using the unaltered reference works exactly at zero shift. -/
theorem first_source {v : ℕ → ℕ → ℤ} (hv : ArrayRules v)
    {P : ℕ → ℤ[X]} (hP : PolynomialRules P) (m k : ℕ) :
    let S := ∑ i ∈ Icc 1 (wt k), ((i:ℤ)+1)^m * (P k).coeff i * (-1:ℤ)^(wt k-i)
    diagonal v (2^m*(2*k+1)) = diagonal v (2^m*(2^(wt k+1)-1)) + S ∧
    (diagonal v (2^m*(2*k+1)) = diagonal v (2^m*(2^wt k-1)) + S ↔ m = 0) := by
  rw [array_eq hv, polynomial_eq hP]
  simp only [polynomial_coeff]
  exact ⟨a380971_first_corrected m k, a380971_first_iff m k⟩

/-- Integer exponents in both versions, and rational arithmetic on both
sides. Filtering from below instead of above gives the full identity. -/
theorem second_source {P : ℕ → ℤ[X]} (hP : PolynomialRules P)
    {n k : ℕ} (h : k < n) :
    let f := fun i => ((P i).coeff (k+1) : ℚ) * (-1:ℚ)^((wt i:ℤ)-k+1)
    a380179 n k = (∑ i ∈ range (2^(n+1)), if k+1 ≤ wt i then f i else 0) ∧
    (a380179 n k = (∑ i ∈ range (2^(n+1)), if wt i ≤ k+1 then f i else 0) ↔ n = k+1) := by
  rw [polynomial_eq hP]
  simp only [polynomial_coeff, Int.cast_natCast]
  exact ⟨a380971_second_corrected h, a380971_second_iff h⟩

/-- Neither printed relation is universal, even considered separately. -/
theorem printed_failures :
    (¬ ∀ m k : ℕ, a380944 (2^m*(2*k+1)) = firstPrinted m k) ∧
    (¬ ∀ n k : ℕ, k < n → a380179 n k = secondPrinted n k) :=
  ⟨fun h => (first_underestimate 1 1 (by decide)).ne (h 1 1).symm,
   fun h => (second_strict (by decide : 0+1 < 2)).ne (h 2 0 (by decide))⟩

end Kurkov
end SequenceProofs
