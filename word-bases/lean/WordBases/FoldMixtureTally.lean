module
public import WordBases.FoldMixtureLaw

/-! Interval counts use an open left endpoint. Subtracting a model expectation makes the error additive across consecutive intervals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def below (u v : ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc u v).filter fun n => discrepancy n < x

def tally (u v : ℕ) (x : ℝ) : ℝ := #(below u v x)

def err (u v : ℕ) (x : ℝ) : ℝ := tally u v x-((v:ℝ)-u)*law x

theorem mem_below : n ∈ below j k x ↔ (j < n ∧ n ≤ k) ∧ discrepancy n < x := by
  rw [below,mem_filter,mem_Ioc]

theorem tally_range (a : j ≤ k) (x : ℝ) :
    0 ≤ tally j k x ∧ tally j k x ≤ (k:ℝ)-j := by
  unfold tally
  have p : #(below j k x) ≤ #(Ioc j k) := card_filter_le ..
  rw [Nat.card_Ioc] at p
  exact ⟨by positivity,(Nat.cast_le.mpr p).trans_eq (Nat.cast_sub a)⟩

theorem tally_add (a : i ≤ j) (b : j ≤ k) (x : ℝ) :
    tally i k x = tally i j x+tally j k x := by
  have d : Disjoint (below i j x) (below j k x) := by
    rw [disjoint_left]
    exact fun _ l r => (mem_below.mp r).1.1.not_ge (mem_below.mp l).1.2
  have u : below i k x = below i j x ∪ below j k x := by
    rw [below,← Ioc_union_Ioc_eq_Ioc a b,filter_union]
    rfl
  rw [tally,tally,tally,u,card_union_of_disjoint d,Nat.cast_add]

theorem err_add (a : i ≤ j) (b : j ≤ k) (x : ℝ) :
    err i k x = err i j x+err j k x := by
  rw [err,err,err,tally_add a b]
  ring

theorem err_size (h : i ≤ j) (x : ℝ) : |err i j x| ≤ (j:ℝ)-i := by
  have d : (0:ℝ) ≤ j-(i:ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr h)
  obtain ⟨a,b⟩ := law_mem x
  obtain ⟨p,q⟩ := tally_range h x
  unfold err
  rw [abs_le]
  constructor
  · linarith only [p,mul_le_mul_of_nonneg_left b d]
  linarith only [q,mul_nonneg d a]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
