module
public import WordBases.ScaledBlock

/-! Expand any number of rows supported on the right. The factorial
multiplier is shared across every complementary minor. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset
variable {s b q : ℕ} {k : Fin s → ℕ}

def windowCost (s b q : ℕ) : ℕ :=
  ∏ j : Fin s, if j.val<b then 1 else (j.val+2).ascFactorial q

private theorem scales_mul (s b q : ℕ) :
    scales (fun i : Fin s => i.val) * (windowCost s b q : ℤ) =
      scales (fun i => if i.val<b then i.val else i.val+q : Fin s → ℕ) := by
  unfold scales windowCost
  rw [Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp only
  split_ifs
  · simp
  rw [← Nat.cast_mul,Nat.factorial_mul_ascFactorial,show i.val+1+q=i.val+q+1 by omega]

theorem scaled_bound (nz : (pascalWindow k).det ≠ 0) (w : Fin s → ℕ)
    (front : ∀ j, j.val<b → w j=j.val) (bound : ∀ j, w j ≤ j.val+q) :
    (pascalWindow k).det ∣ (windowCost s b q : ℤ) * (sampled k w).det := by
  have sub : scales w ∣ scales (fun i => if i.val<b then i.val else i.val+q : Fin s → ℕ) := by
    refine prod_dvd_prod_of_dvd _ _ fun i _ => Int.natCast_dvd_natCast.mpr
      (Nat.factorial_dvd_factorial (Nat.succ_le_succ ?_))
    dsimp only
    split
    · exact (front _ (by assumption)).le
    exact bound _
  rw [← scales_mul] at sub
  obtain ⟨z,hz⟩ := dvd_trans (scaled_block nz w) (mul_dvd_mul sub (dvd_refl (sampled k w).det))
  refine ⟨z,mul_left_cancel₀ (scales_pos (fun i : Fin s => i.val)).ne' ?_⟩
  rwa [← mul_assoc,← mul_assoc]

private theorem unroll (nz : (pascalWindow k).det ≠ 0) (r : ℕ)
    (A : Matrix (Fin (s+r)) (Fin (s+r)) ℤ) (w : Fin (s+r) → ℕ)
    (front : ∀ j, j.val<b → w j=j.val) (bound : ∀ j, w j+r ≤ j.val+q)
    (top : ∀ i j, i.val<r → j.val<b → A i j=0)
    (rest : ∀ (i : Fin s) t j, t.val=i.val+r → A t j=nextColumn k (w j) i) :
    (pascalWindow k).det ∣ (windowCost s b q : ℤ)*A.det := by
  induction r with
  | zero =>
    have e : A = sampled k w := by
      ext i j
      exact rest i i j rfl
    rw [e]
    exact scaled_bound nz w front bound
  | succ r ih =>
    rw [Matrix.det_succ_row_zero,mul_sum]
    apply dvd_sum
    intro j _
    by_cases small : j.val<b
    · simp [top 0 j (by simp) small]
    rw [mul_left_comm]
    apply dvd_mul_of_dvd_right
    have below (i : Fin (s+r)) (l : i.val<b) : j.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show i.val<j.val by omega)
    apply ih _ (fun i => w (j.succAbove i))
    · intro i l
      rw [below i l]
      exact front _ l
    · intro i
      have h := bound (j.succAbove i)
      rcases lt_or_ge i.castSucc j with g|g
      · simp only [Fin.succAbove_of_castSucc_lt j i g,Fin.val_castSucc] at h ⊢
        omega
      simp only [Fin.succAbove_of_le_castSucc j i g,Fin.val_succ] at h ⊢
      omega
    · intro i t a u
      rw [Matrix.submatrix_apply,below _ u]
      exact top _ _ (by rw [Fin.val_succ];omega) u
    · intro i t z a
      exact rest i t.succ _ (by rw [Fin.val_succ];omega)

theorem heavy_dvd_nz (nz : (pascalWindow k).det ≠ 0) (A : Matrix (Fin (s+q)) (Fin (s+q)) ℤ)
    (top : ∀ i j, i.val<q → j.val<b → A i j=0)
    (rest : ∀ (i : Fin s) t j, t.val=i.val+q → A t j=nextColumn k j.val i)
    (unit : A.det^2=1) : volume k ∣ windowCost s b q := by
  have d := unroll (b:=b) (q:=q) nz q A (fun i => i.val)
    (fun _ _ => rfl) (fun _ => le_rfl) top rest
  have e := dvd_mul_of_dvd_left d A.det
  rw [mul_assoc _ A.det A.det,← sq,unit,mul_one] at e
  simpa [volume] using Int.natAbs_dvd_natAbs.mpr e

theorem heavy_dvd (h : StrictMono k) (A : Matrix (Fin (s+q)) (Fin (s+q)) ℤ)
    (top : ∀ i j, i.val<q → j.val<b → A i j=0)
    (rest : ∀ (i : Fin s) t j, t.val=i.val+q → A t j=nextColumn k j.val i)
    (unit : A.det^2=1) : volume k ∣ windowCost s b q := by
  exact heavy_dvd_nz (heavy_nonsingular h) A top rest unit

end WordBases.Pieces.WindowPoly
