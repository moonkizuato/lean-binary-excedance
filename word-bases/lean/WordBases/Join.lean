module

public import WordBases.Coordinates
public import WordBases.Infinite
public import SequenceProofs.WalkKernel

/-! Multiplication of bases by appending a common string of ones to one factor. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows Finset

variable {m n : ℕ}

def join (X : Fin m → ℕ) (Y : Fin n → ℕ) : Fin (m+n) → ℕ :=
  Fin.append X (fun i => appendOnes (Y i) m)

theorem join_left (X : Fin m → ℕ) (Y : Fin n → ℕ) (i : Fin m) :
    join X Y (Fin.castAdd n i) = X i := Fin.append_left _ _ i

theorem join_right (X : Fin m → ℕ) (Y : Fin n → ℕ) (i : Fin n) :
    join X Y (Fin.natAdd m i) = appendOnes (Y i) m := Fin.append_right _ _ i

def highBlock (Y : Fin n → ℕ) (m : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (row (appendOnes (Y i) m) (m+j.val) : ℤ)

private def shear (m i j : ℕ) : ℤ :=
  (if i = j then 1 else 0) + if i = j+1 then ((m+j+2:ℕ) : ℤ) else 0

private theorem shear_det (m n : ℕ) :
    (Matrix.of fun i j : Fin n => shear m i.val j.val).det = 1 := by
  rw [lower_det (shear m)]
  · simp [shear]
  · intro i j hij
    simp [shear,show i ≠ j by omega,show i ≠ j+1 by omega]

private theorem append_next (a m : ℕ) : appendOnes a (m+1) = 2 * appendOnes a m + 1 := by
  have h : 0 < 2^m*(a+1) := by positivity
  unfold appendOnes
  rw [pow_succ',mul_assoc]
  omega

private theorem high_step (Y : Fin n → ℕ) (h : ∀ i, wt (Y i) < n) (m : ℕ) :
    highBlock Y (m+1) = highBlock Y m * Matrix.of (fun i j : Fin n => shear m i.val j.val) := by
  ext i j
  let f (k : ℕ) : ℤ := row (appendOnes (Y i) m) (m+k)
  rw [Matrix.mul_apply]
  change (row (appendOnes (Y i) (m+1)) (m+1+j.val) : ℤ) =
    ∑ l : Fin n, f l.val * shear m l.val j.val
  rw [append_next,show m+1+j.val = m+j.val+1 by omega,row_odd_succ,
    Nat.cast_add,Nat.cast_mul, Fin.sum_univ_eq_sum_range (fun l => f l * shear m l j.val)]
  simp only [shear,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_range,j.isLt,ite_true]
  by_cases hj : j.val+1 < n
  · rw [ite_eq_left hj]
    unfold f
    rw [← Nat.add_assoc,mul_comm (row _ _ : ℤ)]
  · rw [ite_eq_right hj, row_vanish (show wt (appendOnes (Y i) m) < m+j.val+1 by
      rw [wt_append]; have := h i; omega),Nat.cast_zero,mul_zero]

theorem high_det (Y : Fin n → ℕ) (h : ∀ i, wt (Y i) < n) (m : ℕ) :
    (highBlock Y m).det = (Sharp.prefixMatrix Y).det := by
  induction m with
  | zero =>
    have e : highBlock Y 0 = Sharp.prefixMatrix Y := by
      ext i j
      simp [highBlock,Sharp.prefixMatrix,Sharp.sub,Sharp.rows,appendOnes]
    rw [e]
  | succ m ih => rw [high_step Y h,Matrix.det_mul, shear_det, mul_one, ih]

theorem join_det (X : Fin m → ℕ) (Y : Fin n → ℕ) (hx : ∀ i, wt (X i) < m)
    (hy : ∀ i, wt (Y i) < n) :
    (Sharp.prefixMatrix (join X Y)).det = (Sharp.prefixMatrix X).det * (Sharp.prefixMatrix Y).det := by
  let cross : Matrix (Fin n) (Fin m) ℤ :=
    Matrix.of fun i j => (row (appendOnes (Y i) m) j.val : ℤ)
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  have eq : (Sharp.prefixMatrix (join X Y)).submatrix e e =
      Matrix.fromBlocks (Sharp.prefixMatrix X) 0 cross (highBlock Y m) := by
    ext i j
    cases i <;> cases j <;>
      simp only [e,Matrix.submatrix_apply,finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Sharp.prefixMatrix,
        Sharp.sub,Sharp.rows,Matrix.of_apply,join_left,join_right,Fin.val_natAdd,Fin.val_castAdd]
    · rename_i i j
      rw [row_vanish (show wt (X i) < m + j.val by have := hx i; omega)]
      rfl
    all_goals rfl
  rw [← Matrix.det_submatrix_equiv_self e,eq,Matrix.det_fromBlocks_zero₁₂,high_det Y hy]

theorem join_unit {X : Fin m → ℕ} {Y : Fin n → ℕ}
    (hx : Sharp.IsUnitFamily X) (hy : Sharp.IsUnitFamily Y) :
    Sharp.IsUnitFamily (join X Y) := by
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [join_left]; have := hx.1 i; omega
    | right i => rw [join_right,wt_append]; have := hy.1 i; omega
  · rw [join_det X Y hx.1 hy.1,mul_pow,hx.2,hy.2,one_mul]

private theorem app_inj (m : ℕ) : Function.Injective (fun a => appendOnes a m) := by
  intro a b h
  change 2^m*(a+1)-1 = 2^m*(b+1)-1 at h
  have h1 : 0 < 2^m*(a+1) := by positivity
  have h2 : 0 < 2^m*(b+1) := by positivity
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^m)
    (show 2^m*(a+1) = 2^m*(b+1) by omega)
  omega

theorem join_mem {X : Fin m → ℕ} {Y : Fin n → ℕ} {a : ℕ} :
    a ∈ codes (join X Y) ↔ a ∈ codes X ∨ ∃ b ∈ codes Y, appendOnes b m = a := by
  simp only [codes,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,(join_left X Y i).symm⟩
    | right i => exact Or.inr ⟨Y i,⟨i,rfl⟩,(join_right X Y i).symm⟩
  · rintro (⟨i,rfl⟩|⟨b,⟨i,rfl⟩,rfl⟩)
    · exact ⟨_,join_left X Y i⟩
    · exact ⟨_,join_right X Y i⟩

private theorem bound_code {X : Fin m → ℕ} (h : Sharp.IsUnitFamily X)
    {a : ℕ} (ha : a ∈ codes X) : wt a < m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact h.1 i

private theorem join_sub {X X' : Fin m → ℕ} {Y Y' : Fin n → ℕ}
    (h : Sharp.IsUnitFamily X) (h' : Sharp.IsUnitFamily X')
    (e : codes (join X Y) ⊆ codes (join X' Y')) :
    codes X ⊆ codes X' ∧ codes Y ⊆ codes Y' := by
  constructor
  · intro a ha
    rcases join_mem.mp (e (join_mem.mpr (Or.inl ha))) with u|⟨b,_,rfl⟩
    · exact u
    have := bound_code h ha
    rw [wt_append] at this
    omega
  · intro b hb
    rcases join_mem.mp (e (join_mem.mpr (Or.inr ⟨b,hb,rfl⟩))) with u|⟨a,ha,eq⟩
    · have := bound_code h' u
      rw [wt_append] at this
      omega
    rw [← app_inj m eq]
    exact ha

/-- Recover both factors even after forgetting row order. -/
theorem join_injective {X X' : Fin m → ℕ} {Y Y' : Fin n → ℕ}
    (h : Sharp.IsUnitFamily X) (h' : Sharp.IsUnitFamily X')
    (e : codes (join X Y) = codes (join X' Y')) :
    codes X = codes X' ∧ codes Y = codes Y' := by
  obtain ⟨l,r⟩ := join_sub h h' e.subset
  obtain ⟨l',r'⟩ := join_sub h' h e.symm.subset
  exact ⟨Finset.Subset.antisymm l l',Finset.Subset.antisymm r r'⟩

def array (r : ℕ) : (k : ℕ) → (Fin k → ℕ) → Fin (r+5*k) → ℕ
  | 0, _ => Sharp.ones r
  | k+1, t => join (m:=r+5*k) (n:=5) (array r k (fun i => t i.castSucc)) (five (t (Fin.last k)))

theorem array_unit (r k : ℕ) (t : Fin k → ℕ) : Sharp.IsUnitFamily (array r k t) := by
  induction k with
  | zero =>
    change Sharp.IsUnitFamily (Sharp.ones r)
    refine ⟨fun i => ?_,by rw [Sharp.ones_det,one_pow]⟩
    rw [Sharp.ones,wt_mersenne]
    exact i.isLt
  | succ k ih => exact join_unit (ih _) (five_unit _)

/-- One freely chosen run per five rows. All parameters can be recovered. -/
theorem array_injective (r k : ℕ) : Function.Injective (fun t => codes (array r k t)) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro t u e
    change codes (join (array r k (fun i => t i.castSucc)) (five (t (Fin.last k)))) =
      codes (join (array r k (fun i => u i.castSucc)) (five (u (Fin.last k)))) at e
    obtain ⟨l,h⟩ := join_injective (array_unit _ _ _) (array_unit _ _ _) e
    funext i
    by_cases hi : i = Fin.last k
    · subst i
      apply (five_mark _ _).mp
      rw [← h]
      exact (five_mark _ _).mpr rfl
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
    rw [Fin.succAbove_last_apply]
    exact congrFun (ih l) a

end WordBases
