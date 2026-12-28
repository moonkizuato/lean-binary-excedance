module
public import WordBases.EndMinors

/-! Simultaneous integral interpolation for every selected block of columns.
The common multiplier does not depend on the number of light-node choices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset
variable {s : ℕ}

def scales (w : Fin s → ℕ) : ℤ := ∏ j, ((w j + 1).factorial : ℤ)

theorem scales_pos (w : Fin s → ℕ) : 0 < scales w := by
  unfold scales
  apply prod_pos
  intro i _
  positivity

theorem heavy_nonsingular {k : Fin s → ℕ} (h : StrictMono k) : (pascalWindow k).det ≠ 0 := by
  cases s with
  | zero => simp
  | succ n =>
    have lo := sorted_bound h (Fin.last n)
    rw [Fin.val_last] at lo
    have pos := lt_of_lt_of_le (Nat.choose_pos (show n+1≤ k (Fin.last n)+1 by omega)) (volume_span h)
    exact Int.natAbs_ne_zero.mp pos.ne'

/-- The scaled heavy block factors through the original scaled matrix
over the integers. No order is assumed on the sampled columns. -/
theorem scaled_block {k : Fin s → ℕ} (nz : (pascalWindow k).det ≠ 0) (w : Fin s → ℕ) :
    scales (fun j : Fin s => j.val) * (pascalWindow k).det ∣ scales w * (sampled k w).det := by
  let M := pascalWindow k
  let t (j : Fin s) : ℤ := ((j.val+1).factorial : ℤ)
  let b (j : Fin s) : ℤ := ((w j+1).factorial : ℤ)
  let X : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => b j * sampled k w i j
  have step (i j : Fin s) : M.det * t i ∣ (M.adjugate * X) i j := by
    have g := scaled_minor k i (w j)
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec] at g
    convert g using 1
    simp only [Matrix.mul_apply, X, Matrix.of_apply,sampled,Matrix.mulVec,dotProduct,
      M, b, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  choose q hq using step
  let Y : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => t i * q i j
  have eq : M.adjugate * X = M.det • Y := by
    ext i j
    rw [hq,Matrix.smul_apply,smul_eq_mul]
    simp only [Y,Matrix.of_apply,mul_assoc]
  have left := congrArg (fun R => M * R) eq
  change M * (M.adjugate * X) = M * (M.det • Y) at left
  rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul] at left
  have e : X = M * Y := by
    ext i j
    have f := congrArg (fun U : Matrix (Fin s) (Fin s) ℤ => U i j) left
    simp only [Matrix.smul_apply,smul_eq_mul] at f
    exact mul_left_cancel₀ nz f
  have u : X.det = scales w * (sampled k w).det := Matrix.det_mul_row b _
  have v : Y.det = scales (fun j : Fin s => j.val) * (Matrix.of q).det :=
    Matrix.det_mul_column t (Matrix.of q)
  refine ⟨(Matrix.of q).det,?_⟩
  rw [← u,e,Matrix.det_mul,v]
  unfold M
  ring

end WordBases.Pieces.WindowPoly
