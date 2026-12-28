module
public import WordBases.Tail

/-! Splitting a sorted weight profile into blocks of one or two rows. -/
@[expose] public section
namespace WordBases
namespace Tiles
open Finset SequenceProofs RisingRows Tail
variable {m n : ℕ}

def diagonal (m : ℕ) (Y : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => B (Y i) (m+j.val+1)

/-- Only the first block needs a weight bound for this identity. -/
theorem append_det (X : Fin m → ℕ) (Y : Fin n → ℕ) (hx : ∀ i, wt (X i)<m) :
    (blockMatrix (Fin.append X Y)).det = (blockMatrix X).det * (diagonal m Y).det := by
  let cross : Matrix (Fin n) (Fin m) ℤ :=
    Matrix.of fun i j => (B (Y i) (j.val+1):ℤ)
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  have eq : (blockMatrix (Fin.append X Y)).submatrix e e =
      Matrix.fromBlocks (blockMatrix X) 0 cross (diagonal m Y) := by
    ext i j
    cases i <;> cases j <;>
      simp only [e,Matrix.submatrix_apply,finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,blockMatrix,cross,diagonal,
        Matrix.of_apply,Fin.append_left,Fin.append_right,Fin.val_natAdd,Fin.val_castAdd]
    · rename_i i j
      rw [B_above (show wt (X i)+1 < m + j.val + 1 by have := hx i; omega)]
      rfl
  rw [← Matrix.det_submatrix_equiv_self e,eq,Matrix.det_fromBlocks_zero₁₂]

private theorem append_bounds (X : Fin m → ℕ) (Y : Fin n → ℕ) (hx : ∀ i, wt (X i)<m)
    (hy : ∀ i, wt (Y i)<m+n) : ∀ i, wt (Fin.append X Y i) < m+n := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; have := hx i; omega
  | right i => rw [Fin.append_right]; exact hy i

theorem append_unit (X : Fin m → ℕ) (Y : Fin n → ℕ) (hx : ∀ i, wt (X i)<m)
    (hy : ∀ i, wt (Y i)<m+n) :
    Sharp.IsUnitFamily (Fin.append X Y) ↔
      Sharp.IsUnitFamily X ∧ (diagonal m Y).det^2 = 1 := by
  rw [unit_iff_blocks,unit_iff_blocks,and_iff_right (append_bounds X Y hx hy),
      and_iff_right hx,append_det X Y hx,mul_pow,Int.mul_eq_one_iff_eq_one_or_neg_one]
  exact or_iff_left (fun h => by have := sq_nonneg (blockMatrix X).det; omega)

def one (X : Fin m → ℕ) (x : ℕ) : Fin (m+1) → ℕ := Fin.append X ![x]
def two (X : Fin m → ℕ) (x y : ℕ) : Fin (m+2) → ℕ := Fin.append X ![x,y]

private theorem one_tail {x : ℕ} (h : wt x = m) : ∀ i : Fin 1, wt (![x] i) < m+1 := by
  intro i
  rw [Subsingleton.elim i 0]
  exact Nat.lt_succ_of_le h.le

private theorem two_tail {x y : ℕ} (a : wt x = m+1) (b : wt y = m+1) :
    ∀ i : Fin 2, wt (![x,y] i) < m+2 := by
  intro i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact Nat.lt_succ_of_le a.le
  · exact Nat.lt_succ_of_le b.le

theorem one_iff (X : Fin m → ℕ) {x : ℕ} (hx : ∀ i, wt (X i)<m) (a : wt x=m) :
    Sharp.IsUnitFamily (one X x) ↔ Sharp.IsUnitFamily X ∧ x=2^m-1 := by
  have e : (diagonal m ![x]).det = last x := by
    rw [Matrix.det_fin_one,last,a]; rfl
  rw [one,append_unit X _ hx (one_tail a),e,sq,Int.mul_eq_one_iff_eq_one_or_neg_one,
    and_self,and_self,or_iff_left (by have := last_pos x;omega),last_one_iff,a]

theorem two_iff (X : Fin m → ℕ) {x y : ℕ} (hx : ∀ i, wt (X i)<m)
    (a : wt x=m+1) (b : wt y=m+1) :
    Sharp.IsUnitFamily (two X x y) ↔ Sharp.IsUnitFamily X ∧
      ((x=2^(m+1)-1 ∧ y=bent m) ∨ (y=2^(m+1)-1 ∧ x=bent m)) := by
  have e : (diagonal m ![x,y]).det = minor x y := by
    rw [Matrix.det_fin_two,minor,last,last,a,b]; rfl
  rw [two,append_unit X _ hx (two_tail a b),e,minor_iff a b]

private theorem append_codes (X : Fin m → ℕ) (Y : Fin n → ℕ) {x : ℕ} :
    x ∈ codes (Fin.append X Y) ↔ x ∈ codes X ∨ x ∈ codes Y := by
  simp only [codes,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left j => exact Or.inl ⟨j,(Fin.append_left _ _ _).symm⟩
    | right j => exact Or.inr ⟨j,(Fin.append_right _ _ _).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ i⟩
    · exact ⟨_,Fin.append_right _ _ i⟩

theorem one_codes (X : Fin m → ℕ) (x : ℕ) : codes (one X x) = insert x (codes X) := by
  ext a
  rw [one,append_codes,mem_insert,or_comm]
  simp [codes,eq_comm]

theorem two_codes (X : Fin m → ℕ) (x y : ℕ) :
    codes (two X x y) = insert x (insert y (codes X)) := by
  ext a
  rw [two,append_codes,mem_insert,mem_insert,or_comm]
  simp [codes,Fin.exists_fin_succ,eq_comm,or_assoc]

/-- A weight profile is read from left to right. A block beginning at m
is either a single weight m or two copies of weight m+1. -/
inductive Tiled : {m : ℕ} → (Fin m → ℕ) → Prop where
  | empty (X : Fin 0 → ℕ) : Tiled X
  | single {m : ℕ} {X : Fin m → ℕ} {x : ℕ} (old : Tiled X) (a : wt x=m) :
      Tiled (one X x)
  | pair {m : ℕ} {X : Fin m → ℕ} {x y : ℕ} (old : Tiled X) (a : wt x=m+1) (b : wt y=m+1) :
      Tiled (two X x y)

theorem tiled_bound {X : Fin m → ℕ} (h : Tiled X) : ∀ i, wt (X i)<m := by
  induction h with
  | empty => exact fun i => Fin.elim0 i
  | single _ a ih => exact append_bounds _ _ ih (one_tail a)
  | pair _ a b ih => exact append_bounds _ _ ih (two_tail a b)

private theorem split_one (X : Fin (m+1) → ℕ) :
    ∃ (Z : Fin m → ℕ) (x : ℕ), X = one Z x := by
  refine ⟨fun i => X (i.castAdd 1),X (Fin.natAdd m (0:Fin 1)),?_⟩
  unfold one
  have h : ![X (Fin.natAdd m (0:Fin 1))] = fun i => X (Fin.natAdd m i) := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h,Fin.append_castAdd_natAdd]

private theorem split_two (X : Fin (m+2) → ℕ) :
    ∃ (Z : Fin m → ℕ) (x y : ℕ), X = two Z x y := by
  let u := fun i : Fin 2 => X (Fin.natAdd m i)
  refine ⟨fun i => X (i.castAdd 2),u 0,u 1,?_⟩
  have h : ![u 0,u 1] = u := by
    ext i
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl <;> rfl
  rw [two,h]
  exact Fin.append_castAdd_natAdd.symm

private theorem empty_codes (X : Fin 0 → ℕ) : codes X = ∅ := by simp [codes]

private theorem pair_canonical (X : Fin m → ℕ) {x y : ℕ}
    (p : (x=2^(m+1)-1 ∧ y=bent m) ∨ (y=2^(m+1)-1 ∧ x=bent m)) :
    codes (two X x y) = insert (2^(m+1)-1) (insert (bent m) (codes X)) := by
  rw [two_codes]
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact insert_comm _ _ _

/-- Any two unit families with the same tiled profile have the same code set. -/
theorem unique {X Y : Fin m → ℕ} (h : Tiled X) (hx : Sharp.IsUnitFamily X)
    (hy : Sharp.IsUnitFamily Y) (w : ∀ i, wt (X i) = wt (Y i)) : codes X=codes Y := by
  induction h with
  | empty => rw [empty_codes,empty_codes]
  | @single n X x old a ih =>
    obtain ⟨Z,z,rfl⟩ := split_one Y
    have tail : wt z=n := by
      have t := w (Fin.natAdd n (0:Fin 1))
      rw [one,one,Fin.append_right,Fin.append_right] at t
      exact (show wt x=wt z from t).symm.trans a
    have pre (i : Fin n) : wt (X i)=wt (Z i) := by
      have t := w (i.castAdd 1)
      rwa [one,one,Fin.append_left,Fin.append_left] at t
    have zb (i : Fin n) : wt (Z i)<n := by rw [← pre];exact tiled_bound old i
    obtain ⟨u,v⟩ := (one_iff X (tiled_bound old) a).mp hx
    obtain ⟨j,k⟩ := (one_iff Z zb tail).mp hy
    rw [one_codes,one_codes,v,k,ih u j pre]
  | @pair n X x y old a b ih =>
    obtain ⟨Z,z,t,rfl⟩ := split_two Y
    have tail : wt z=n+1 ∧ wt t=n+1 := by
      have r := w (Fin.natAdd n (0:Fin 2))
      have s := w (Fin.natAdd n (1:Fin 2))
      rw [two,two,Fin.append_right,Fin.append_right] at r s
      exact ⟨(show wt x=wt z from r).symm.trans a,(show wt y=wt t from s).symm.trans b⟩
    have pre (i : Fin n) : wt (X i)=wt (Z i) := by
      have q := w (i.castAdd 2)
      rwa [two,two,Fin.append_left,Fin.append_left] at q
    have zb (i : Fin n) : wt (Z i)<n := by rw [← pre];exact tiled_bound old i
    obtain ⟨u,v⟩ := (two_iff X (tiled_bound old) a b).mp hx
    obtain ⟨j,k⟩ := (two_iff Z zb tail.1 tail.2).mp hy
    rw [pair_canonical X v,pair_canonical Z k,ih u j pre]

private theorem build {X : Fin m → ℕ} (h : Tiled X) :
    ∃ W : Fin m → ℕ, Tiled W ∧ Sharp.IsUnitFamily W ∧ ∀ i, wt (W i) = wt (X i) := by
  induction h with
  | empty X =>
    exact ⟨X,.empty _,⟨fun i => Fin.elim0 i,by rw [Matrix.det_fin_zero,one_pow]⟩,fun _ => rfl⟩
  | @single n X x old a ih =>
    obtain ⟨Z,hz,h,w⟩ := ih
    refine ⟨one Z (2^n-1),.single hz (wt_mersenne n),
      (one_iff _ h.1 (wt_mersenne n)).mpr ⟨h,rfl⟩,?_⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [one,one,Fin.append_left,Fin.append_left,w]
    | right i =>
      rw [one,one,Fin.append_right,Fin.append_right, Subsingleton.elim i 0]
      exact (wt_mersenne _).trans a.symm
  | @pair n X x y old a b ih =>
    obtain ⟨Z,hz,h,w⟩ := ih
    refine ⟨two Z (2^(n+1)-1) (bent n),.pair hz (wt_mersenne _) (bent_spec n).1,
      (two_iff _ h.1 (wt_mersenne _) (bent_spec n).1).mpr ⟨h,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [two,two,Fin.append_left,Fin.append_left,w]
    | right i =>
      rw [two,two,Fin.append_right,Fin.append_right]
      rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
      · exact (wt_mersenne _).trans a.symm
      · exact (bent_spec n).1.trans b.symm

/-- Existence and uniqueness at the level of unordered sets. -/
theorem profile {X : Fin m → ℕ} (h : Tiled X) :
    ∃! S : Finset ℕ, ∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧
      (∀ i, wt (W i) = wt (X i)) ∧ S = codes W := by
  obtain ⟨W,t,u,w⟩ := build h
  refine ⟨codes W,⟨W,u,w,rfl⟩,?_⟩
  rintro S ⟨Y,v,q,rfl⟩
  exact (unique t u v (fun i => (w i).trans (q i).symm)).symm

end Tiles
end WordBases
