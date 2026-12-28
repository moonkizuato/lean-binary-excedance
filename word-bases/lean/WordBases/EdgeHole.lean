module
public import WordBases.EdgeGap

/-! The one missing node, both as a set and as a determinant pivot. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

structure Omit (y : Fin n → ℕ) (u : ℕ) : Prop where
  mem : u ∈ Icc 1 (n+1)
  inj : Function.Injective y
  rest : ∀ i, y i ∈ (Icc 1 (n+1)).erase u

variable {y : Fin n → ℕ}

theorem Omit.image (hy : Omit y u) :
    univ.image y = (Icc 1 (n+1)).erase u := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact hy.rest i
  rw [card_erase_of_mem hy.mem,Nat.card_Icc,card_image_of_injective _ hy.inj,
      card_univ,Fintype.card_fin]
  omega

theorem omit_exists (p : u ∈ Icc 1 (n+1)) : ∃ y : Fin n → ℕ, Omit y u := by
  let S := (Icc 1 (n+1)).erase u
  have card : S.card=n := by rw [show S=_ from rfl,card_erase_of_mem p,Nat.card_Icc];omega
  exact ⟨S.orderEmbOfFin card,p,(S.orderEmbOfFin card).injective,S.orderEmbOfFin_mem card⟩

theorem find_omission (inj : Function.Injective y) (bounds : ∀ i, y i ∈ Icc 1 (n+1)) :
    ∃ u, Omit y u := by
  have sub : univ.image y ⊆ Icc 1 (n+1) := image_subset_iff.mpr (fun i _ => bounds i)
  have sz : (Icc 1 (n+1) \ univ.image y).card=1 := by
    rw [card_sdiff_of_subset sub,Nat.card_Icc,card_image_of_injective _ inj,
        card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,e⟩ := card_eq_one.mp sz
  have q : u ∈ Icc 1 (n+1) \ univ.image y := by rw [e];simp
  obtain ⟨p,r⟩ := mem_sdiff.mp q
  refine ⟨u,p,inj,fun i => mem_erase.mpr ⟨?_,bounds i⟩⟩
  exact fun a => r (mem_image.mpr ⟨i,mem_univ _,a⟩)

private theorem one_pivot (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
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

theorem Omit.absolute (hy : Omit y u) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (rest : ∀ (i : Fin n) j, A i.succ j=((y i).choose (j.val+1):ℤ)) :
    A.det.natAbs = (response (A 0) u).natAbs := by
  let g : Fin (n+1) → ℕ := Fin.cons u y
  have inj : Function.Injective g := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy.inj⟩
    rintro ⟨i,hi⟩
    exact (mem_erase.mp (hy.rest i)).1 hi
  have ok (i) : 0<g i ∧ g i≤n+1 := by
    cases i using Fin.cases with
    | zero => simp only [g,Fin.cons_zero];exact mem_Icc.mp hy.mem
    | succ i => simp only [g,Fin.cons_succ];exact mem_Icc.mp (mem_erase.mp (hy.rest i)).2
  have low (i : Fin n) (j : Fin (n+1)) :
      (A*pivotMap g) i.succ j = if i.succ=j then 1 else 0 := by
    have e := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ => M i.succ j)
      (inverse_node g ok inj)
    simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply] at e
    simpa only [Matrix.mul_apply,rest,g,Fin.cons_succ] using e
  have e := congrArg Int.natAbs (one_pivot _ low)
  rw [Matrix.det_mul,Int.natAbs_mul,pivot_unit g ok inj,mul_one,pivot_entry,Int.natAbs_mul] at e
  simpa [Int.natAbs_pow,g] using e

theorem Omit.score_det (hy : Omit y u) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hd : h+d=n) (hi : w≤h+1)
    (left : ∀ j, A 0 j=nodeRow (h,w) j.rev)
    (rest : ∀ (i : Fin n) j, A i.succ j=((y i).choose (j.val+1):ℤ)) :
    A.det.natAbs=(score d w u).natAbs := by
  have a := mem_Icc.mp hy.mem
  rw [hy.absolute A rest,show A 0=(fun j => nodeRow (h,w) j.rev) from funext left,
      light_response hd hi a.1 a.2,Int.natAbs_mul]
  simp [Int.natAbs_pow]

end WordBases.Pieces.WindowPoly.Edge
