module
public import WordBases.FoldEndsTableTop

/-! The two adjacent central splits, with an exact difference of products. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def lower (n : ℕ) := (n-1)/2
def higher (n : ℕ) := n/2
def central (n i j : ℕ) := (i=lower n ∧ j=higher n) ∨ (i=higher n ∧ j=lower n)
def splitValue (z : ℝ) (n : ℕ) := rate z (lower n) * rate z (higher n)
def best (z : ℝ) (n : ℕ) := max (side z n) (splitValue z n)

theorem halves (hn : 3 ≤ n) :
    0 < lower n ∧ 0 < higher n ∧ lower n+1+higher n=n ∧
      lower n ≤ higher n ∧ higher n ≤ lower n+1 := by
  unfold lower higher
  omega

theorem rate_gap (z : ℝ) (e : i+1+j=n) (hn : 3 ≤ n) :
    splitValue z n - rate z i * rate z j =
    ((lower n:ℝ)-i)*((j:ℝ)-lower n)*z^4 := by
  have h : higher n+i+lower n=i+i+j := by have := halves hn;omega
  have h' : (higher n:ℝ)=(i:ℝ)+j-lower n := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : higher n+lower n=i+j)
  unfold splitValue rate
  rw [h']
  ring

theorem ordered (hz : 0 < z) (e : i+1+j=n) (hn : 3 ≤ n) (g : i ≤ j) :
    rate z i * rate z j ≤ splitValue z n ∧
      (rate z i * rate z j = splitValue z n → central n i j) := by
  rcases (halves hn) with ⟨_,_,a,b,c⟩
  by_cases h : i=lower n
  · have f : j=higher n := by omega
    exact ⟨by rw [h,f,splitValue],fun _ => Or.inl ⟨h,f⟩⟩
  have p : (i:ℝ) < lower n := by exact_mod_cast (by omega : i < lower n)
  have q : (lower n:ℝ) < j := by exact_mod_cast (by omega : lower n < j)
  have r : rate z i * rate z j < splitValue z n := by
    rw [← sub_pos,rate_gap z e hn]
    exact mul_pos (mul_pos (sub_pos.mpr p) (sub_pos.mpr q)) (pow_pos hz _)
  exact ⟨r.le,fun w => (r.ne w).elim⟩

theorem balanced (hz : 0 < z) (e : i+1+j=n) (hn : 3 ≤ n) :
    rate z i * rate z j ≤ splitValue z n ∧
      (rate z i * rate z j = splitValue z n ↔ central n i j) := by
  have u : central n i j → rate z i * rate z j = splitValue z n := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    exact mul_comm ..
  rcases le_total i j with h|h
  · have p := ordered hz e hn h
    exact ⟨p.1,p.2,u⟩
  have p := ordered hz (show j+1+i=n by omega) hn h
  refine ⟨by rw [mul_comm];exact p.1,?_,u⟩
  intro k
  rw [mul_comm] at k
  unfold central at *
  tauto

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
