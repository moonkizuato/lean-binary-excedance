module
public import WordBases.FoldMixtureOptimal
public import WordBases.FoldMixtureSharp

/-! Count successes of an integer predictor on an interval of lengths. Closed necessary and open sufficient conditions will cover every convention at half ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def correctSet (f : ℕ → ℤ) (i j : ℕ) := (Ioc i j).filter fun n => f n = count3 n

def hits (f : ℕ → ℤ) (i j : ℕ) : ℝ := #(correctSet f i j)

theorem mem_correct : n ∈ correctSet pred i j ↔ (i < n ∧ n ≤ j) ∧ pred n = count3 n := by
  rw [correctSet,mem_filter,mem_Ioc]

theorem hits_add (f : ℕ → ℤ) (a : i ≤ j) (b : j ≤ k) :
    hits f i k = hits f i j+hits f j k := by
  have d : Disjoint (correctSet f i j) (correctSet f j k) := by
    rw [disjoint_left]
    exact fun _ l r => (mem_correct.mp r).1.1.not_ge (mem_correct.mp l).1.2
  have u : correctSet f i k = correctSet f i j ∪ correctSet f j k := by
    rw [correctSet,← Ioc_union_Ioc_eq_Ioc a b,filter_union]
    rfl
  rw [hits,hits,hits,u,card_union_of_disjoint d,Nat.cast_add]

theorem hits_le (f : ℕ → ℤ) (h : i ≤ j) : hits f i j ≤ (j:ℝ)-i := by
  have p : #(correctSet f i j) ≤ #(Ioc i j) := card_filter_le ..
  rw [Nat.card_Ioc] at p
  exact (Nat.cast_le.mpr p).trans_eq (Nat.cast_sub h)

theorem upper_test (A : a ≤ b)
    (p : ∀ n : ℕ, i < n → n ≤ j → pred n = count3 n → a ≤ discrepancy n ∧ discrepancy n ≤ b)
    (v : 0 < t) : hits pred i j+tally i j a ≤ tally i j (b+t) := by
  have d : Disjoint (correctSet pred i j) (below i j a) := by
    rw [disjoint_left]
    intro n u h
    obtain ⟨⟨l,r⟩,e⟩ := mem_correct.mp u
    exact (mem_below.mp h).2.not_ge (p n l r e).1
  have u : correctSet pred i j ∪ below i j a ⊆ below i j (b+t) := by
    intro n h
    rw [mem_below]
    rcases mem_union.mp h with g|g
    · obtain ⟨⟨l,r⟩,e⟩ := mem_correct.mp g
      exact ⟨⟨l,r⟩,lt_of_le_of_lt (p n l r e).2 (by linarith only [v])⟩
    obtain ⟨e,q⟩ := mem_below.mp g
    exact ⟨e,by linarith only [q,v,A]⟩
  have h := card_le_card u
  rw [card_union_of_disjoint d] at h
  unfold hits tally
  exact_mod_cast h

theorem lower_test
    (p : ∀ n : ℕ, i < n → n ≤ j → a < discrepancy n → discrepancy n < b → pred n = count3 n)
    (v : 0 < t) : tally i j b ≤ hits pred i j+tally i j (a+t) := by
  have u : below i j b ⊆ correctSet pred i j ∪ below i j (a+t) := by
    intro n h
    obtain ⟨⟨l,r⟩,e⟩ := mem_below.mp h
    rw [mem_union,mem_correct,mem_below]
    by_cases q : discrepancy n < a+t
    · exact Or.inr ⟨⟨l,r⟩,q⟩
    exact Or.inl ⟨⟨l,r⟩,p _ l r (by linarith only [v,q]) e⟩
  have h := (card_le_card u).trans (card_union_le ..)
  unfold hits tally
  exact_mod_cast h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
