module
public import WordBases.EqualLetters

/-! Uniqueness for consecutive constant pieces at arbitrary offsets. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Multiplicity Finset
variable {m n r s : ℕ} {c : Fin n → ℕ}

/-- An interval may not change value before reaching its current endpoint. -/
def Flat (c : Fin n → ℕ) := ∀ i j, i≤j → j.val≤c i → c j=c i

theorem local_cut_det (m : ℕ) (X : Fin r → ℕ) (Y : Fin s → ℕ)
    (hx : ∀ i, wt (X i)<m+r) :
    (Tiles.diagonal m (Fin.append X Y)).det =
      (Tiles.diagonal m X).det * (Tiles.diagonal (m+r) Y).det := by
  let cross : Matrix (Fin s) (Fin r) ℤ :=
    Matrix.of fun i j => (B (Y i) (m+j.val+1):ℤ)
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  have eq : (Tiles.diagonal m (Fin.append X Y)).submatrix e e =
      Matrix.fromBlocks (Tiles.diagonal m X) 0 cross (Tiles.diagonal (m+r) Y) := by
    ext i j
    cases i <;> cases j <;>
      simp only [e,Matrix.submatrix_apply,finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,cross,Tiles.diagonal,
        Matrix.of_apply,Fin.append_left,Fin.append_right,Fin.val_natAdd,Fin.val_castAdd]
    · rename_i i j
      rw [B_above (show wt (X i)+1 < m + (r+j.val) + 1 by have := hx i; omega)]
      rfl
    · rw [Nat.add_assoc m r]
  rw [← Matrix.det_submatrix_equiv_self e,eq,Matrix.det_fromBlocks_zero₁₂]

private theorem split_equal (c : Fin (r+s) → ℕ) (a : ∀ i, i.val≤c i)
    (head : ∀ i, i.val<r → c i+1=r)
    {S : Finset ℕ} (h : S ∈ single m c) :
    ∃ T ∈ single (m+r) (fun j : Fin s => c (Fin.natAdd r j)-r),
      S = codes (fun i : Fin r => letter i.val (m+r-1-i.val)) ∪ T := by
  obtain ⟨⟨W,d,w,rfl⟩,p⟩ := h
  let X (i : Fin r) := W (i.castAdd s)
  let Y (j : Fin s) := W (Fin.natAdd r j)
  have eq : Fin.append X Y = W := Fin.append_castAdd_natAdd
  have weight (i : Fin r) : wt (X i)+1=m+r := by
    rw [show X i=W _ from rfl,w,raised,Nat.add_assoc,head _ (by simp)]
  have sm (i : Fin (r+s)) := p (W i) (mem_image_of_mem W (mem_univ _))
  have cut := local_cut_det m X Y (fun i => by have := weight i; omega)
  rw [eq] at cut
  rw [cut,mul_pow,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
  obtain ⟨dX,dY⟩ := d.resolve_right (fun e => by
    have := sq_nonneg (Tiles.diagonal m X).det
    omega)
  refine ⟨codes Y,⟨⟨Y,dY,?_,rfl⟩,?_⟩,?_⟩
  · intro j
    have g := a (Fin.natAdd r j)
    rw [Fin.val_natAdd] at g
    unfold Y
    rw [w,raised,raised]
    omega
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact sm _
  · rw [← equal_codes X dX weight (fun i => sm _),← append_codes,eq]

private theorem reduce_flat (n r s : ℕ) (e : r+s=n) (m : ℕ) (c : Fin n → ℕ)
    (a : ∀ i, i.val≤c i ∧ c i<n) (f : Flat c) (head : ∀ i, i.val<r → c i+1=r)
    (ih : ∀ b : Fin s → ℕ, (∀ j, j.val≤b j ∧ b j<s) → Flat b →
      (single (m+r) b).Subsingleton) :
    (single m c).Subsingleton := by
  subst n
  let b (i : Fin s) := c (Fin.natAdd r i)-r
  have ab (i : Fin s) : i.val≤b i ∧ b i<s := by
    have g := a (Fin.natAdd r i)
    rw [Fin.val_natAdd] at g
    unfold b
    omega
  have fb : Flat b := by
    intro i j le lo
    have g := a (Fin.natAdd r i)
    rw [Fin.val_natAdd] at g
    unfold b at lo ⊢
    rw [f (Fin.natAdd r i) (Fin.natAdd r j) (by simp only [Fin.le_def,Fin.val_natAdd] at le ⊢;omega)
      (by rw [Fin.val_natAdd];omega)]
  intro S hs T ht
  obtain ⟨U,hu,rfl⟩ := split_equal c (fun i => (a i).1) head hs
  obtain ⟨V,hv,rfl⟩ := split_equal c (fun i => (a i).1) head ht
  rw [ih b ab fb hu hv]

theorem flat_subsingleton (m : ℕ) (a : ∀ i, i.val≤c i ∧ c i<n) (f : Flat c) :
    (single m c).Subsingleton := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero =>
      rintro _ ⟨⟨X,_,_,rfl⟩,_⟩ _ ⟨⟨Y,_,_,rfl⟩,_⟩
      exact congrArg codes (funext fun i => Fin.elim0 i)
    | succ n =>
      have bound := a 0
      refine reduce_flat (n+1) (c 0+1) (n+1-(c 0+1)) (by omega) m c a f ?_ ?_
      · intro i hi
        rw [f 0 i (Fin.zero_le _) (by omega)]
      · intro b ab fb
        exact ih _ (by omega) _ ab fb

end WordBases.Pieces.WindowPoly
