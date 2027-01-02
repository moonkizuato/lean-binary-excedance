module
public import WordBases.FoldMixtureShare

/-! The left endpoints in order of increasing cell label. Integer identities record reflection, the two outer components and the two next components. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def offset (i : ℕ) : ℤ :=
  27*(subtotal (i+1):ℤ)-62*(((i+1)%27:ℕ):ℤ)

def edge (i : ℕ) : ℝ := offset i

theorem change_label (h : 2500 ≤ j) (i : ℕ) :
    residual3 (27*j+i+1) = edge i := by
  have a : 67500 ≤ 27*j+i+1 := by omega
  have b : (27*j+i+1)%27=(i+1)%27 := by omega
  rw [residue3 a,edge,offset,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,subtotal,subtotal,b]
  norm_num

theorem outside_edges :
    edge 9 = -26 ∧ edge 17 = 18 ∧ edge 11 = 12 ∧ edge 15 = -20 := by
  have a : offset 9 = -26 ∧ offset 17 = 18 ∧ offset 11 = 12 ∧ offset 15 = -20 := by decide
  unfold edge
  exact_mod_cast a

theorem middle_edges (h : i < 27) (l : i ≠ 9) (r : i ≠ 17) :
    -20 ≤ edge i ∧ edge i ≤ 12 := by
  have b : ∀ k : Fin 27, k.val ≠ 9 → k.val ≠ 17 →
      -20 ≤ offset k.val ∧ offset k.val ≤ 12 := by decide
  unfold edge
  exact_mod_cast b ⟨i,h⟩ l r

theorem edge_range (h : i < 27) : -26 ≤ edge i ∧ edge i ≤ 18 := by
  by_cases l : i=9
  · rw [l,outside_edges.1]
    norm_num
  by_cases r : i=17
  · rw [r,outside_edges.2.1]
    norm_num
  obtain ⟨a,b⟩ := middle_edges h l r
  constructor <;> linarith only [a,b]

theorem reflection (h : i < 27) : edge i + edge (26-i) = -8 := by
  have b : ∀ k : Fin 27, offset k.val + offset (26-k.val) = -8 := by decide
  unfold edge
  exact_mod_cast b ⟨i,h⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
