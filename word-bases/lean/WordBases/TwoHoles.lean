module
public import WordBases.AlternatingRows

/-! Two missing indices reduce the full determinant to order two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset
variable {n : ℕ}

private theorem one_head (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : ∀ (i : Fin n) j, A i.succ j = if i.succ=j then 1 else 0) :
    A.det=A 0 0 := by
  have e : A.submatrix Fin.succ Fin.succ=1 := by
    ext i j
    simp [h,Matrix.one_apply]
  rw [Matrix.det_succ_column_zero,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Fin.succAbove_zero,e,Matrix.det_one]
    simp
  intro i _ hi
  obtain ⟨t,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  simp [h]

private theorem two_head (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (h : ∀ (i : Fin n) j, A i.succ.succ j = if i.succ.succ=j then 1 else 0) :
    A.det = A 0 0 * A (Fin.succ 0) (Fin.succ 0) - A 0 (Fin.succ 0) * A (Fin.succ 0) 0 := by
  have e : (A.submatrix Fin.succ Fin.succ).det = A (Fin.succ 0) (Fin.succ 0) := by
    apply one_head
    intro i j
    simp [h]
  have f : (A.submatrix (Fin.succ 0).succAbove Fin.succ).det = A 0 (Fin.succ 0) := by
    rw [one_head]
    · simp
    intro i j
    rw [Matrix.submatrix_apply,Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]),h]
    simp
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.succAbove_zero,e,f]
  simp [h];ring

def nodes (k : Fin n → ℕ) (a b : ℕ) : Fin (n+2) → ℕ :=
  Fin.cons a (Fin.cons b (fun i => k i+1))

structure Missing (k : Fin n → ℕ) (a b : ℕ) : Prop where
  apos : 0<a
  lt : a<b
  bound : b≤n+2
  cap : ∀ i, k i+1≤n+2
  inj : Function.Injective k
  away : ∀ i, k i+1≠a ∧ k i+1≠b

theorem Missing.ok {k : Fin n → ℕ} {a b} (h : Missing k a b) (i : Fin (n+2)) :
    0<nodes k a b i ∧ nodes k a b i≤n+2 := by
  have u := h.apos
  have v := h.lt
  have w := h.bound
  cases i using Fin.cases with
  | zero => simp only [nodes,Fin.cons_zero];omega
  | succ i =>
    cases i using Fin.cases with
    | zero => simp only [nodes,Fin.cons_zero,Fin.cons_succ];omega
    | succ i => simpa [nodes] using h.cap i

theorem Missing.one_to_one {k : Fin n → ℕ} {a b} (h : Missing k a b) :
    Function.Injective (nodes k a b) := by
  intro i j
  have e := h.lt.ne
  have f (u) := (h.away u).1
  have g (u) := (h.away u).2
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · rename_i j
    cases j using Fin.cases
    · simp [nodes,e]
    · rename_i j; simp [nodes,(f j).symm]
  · rename_i i
    cases i using Fin.cases
    · simp [nodes,e.symm]
    · rename_i i;simp [nodes,f i]
  · rename_i i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · rename_i j;simp [nodes,(g j).symm]
    · rename_i i;simp [nodes,g i]
    · simp [nodes,h.inj.eq_iff]

theorem missing_pair {k : Fin n → ℕ} (inj : Function.Injective k)
    (cap : ∀ i, k i+1≤n+2) : ∃ a b, Missing k a b := by
  let S := univ.image (fun i => k i+1)
  have sub : S ⊆ Icc 1 (n+2) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.succ_pos _, cap i⟩
  have count : S.card=n := by
    rw [show S=_ from rfl,card_image_of_injective _ (by
      intro i j e
      exact inj (Nat.add_right_cancel e)),card_univ,Fintype.card_fin]
  have pair : (Icc 1 (n+2) \ S).card=2 := by
    rw [card_sdiff_of_subset sub,Nat.card_Icc,count]
    omega
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp pair
  have mem (t : ℕ) (ht : t=a ∨ t=b) : 1≤t ∧ t≤n+2 ∧ ∀ i, k i+1≠t := by
    have v : t ∈ (Icc 1 (n+2) \ S) := by rw [eq];simp [ht]
    obtain ⟨p,q⟩ := mem_sdiff.mp v
    exact ⟨(mem_Icc.mp p).1,(mem_Icc.mp p).2,fun i e => q (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩
  have l := mem a (.inl rfl)
  have r := mem b (.inr rfl)
  rcases lt_or_gt_of_ne ne with t|t
  · exact ⟨a,b,l.1,t,r.2.1,cap,inj,fun i => ⟨l.2.2 i,r.2.2 i⟩⟩
  exact ⟨b,a,r.1,t,l.2.1,cap,inj,fun i => ⟨r.2.2 i,l.2.2 i⟩⟩

def pairEval (u v : Fin n → ℤ) (a b : ℕ) : ℤ :=
  response u a * response v b - response u b * response v a

theorem missing_det {k : Fin n → ℕ} {a b : ℕ} (h : Missing k a b)
    (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (rest : ∀ (i : Fin n) j, A i.succ.succ j=nextColumn k j.val i) :
    A.det.natAbs = (pairEval (A 0) (A (Fin.succ 0)) a b).natAbs := by
  let g := nodes k a b
  let T := pivotMap g
  have low (i : Fin n) (j : Fin (n+2)) :
      (A*T) i.succ.succ j = if i.succ.succ=j then 1 else 0 := by
    have e := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℤ => M i.succ.succ j)
      (inverse_node g h.ok h.one_to_one)
    simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply] at e
    simpa only [Matrix.mul_apply,rest,T,nextColumn,g,nodes,Fin.cons_succ] using e
  have p : T.det.natAbs=1 := pivot_unit g h.ok h.one_to_one
  have q : (A*T).det=pairEval (A 0) (A (Fin.succ 0)) a b * ((-1:ℤ)^a*(-1:ℤ)^b) := by
    rw [two_head _ low]
    simp only [T,pivot_entry,g,nodes,Fin.cons_zero,Fin.cons_succ,pairEval]
    ring
  have e := congrArg Int.natAbs q
  rw [Matrix.det_mul,Int.natAbs_mul,p,mul_one] at e
  simpa [Int.natAbs_mul,Int.natAbs_pow] using e

end WordBases.Pieces.WindowPoly
