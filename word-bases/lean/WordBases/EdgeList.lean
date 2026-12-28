module
public import WordBases.EdgeCodes

/-! Equivalence for unordered bases at initial offset, with no computation
premise and with both node coordinates explicit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

theorem back_square (W : Fin n → ℕ) (top : ∀ i, wt (W i)<0+n) :
    (backwards 0 W).det^2=(Tiles.diagonal 0 W).det^2 := by
  rw [backwards,Matrix.det_permute',mul_pow,same_det _ _ top]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=n))) with e|e <;>
    rw [e] <;> simp

private theorem int_unit {z : ℤ} (g : z.natAbs=1) : z^2=1 := by
  have : z=1 ∨ z= -1 := by omega
  rcases this with rfl|rfl <;> decide

variable {y : Fin n → ℕ} {W : Fin (n+1) → ℕ}

private theorem coded (hy : Omit y u) (e : W 0=nodeWord h w)
    (f : ∀ i : Fin n, W i.succ=nodeWord n (y i)) :
    codes W=basis n h (w,u) := by
  rw [codes_front,e,show (fun i => W i.succ) = nodeWord n ∘ y from funext f]
  simp only [basis,codes,← hy.image,image_image]

private theorem test (hy : Omit y u) (pos : 0<d) (hd : h+d=n) (a : w ∈ Icc 1 (h+1))
    (e : W 0=nodeWord h w) (f : ∀ i : Fin n, W i.succ=nodeWord n (y i)) :
    (backwards 0 W).det.natAbs=1 ↔ Hit d w u := by
  have hi := mem_Icc.mp a
  rw [hy.score_det _ hd hi.2 (code_row _ a e)
    (fun i => code_top i.succ (mem_erase.mp (hy.rest i)).2 (f i))]
  exact score_iff pos hi.1 (mem_Icc.mp hy.mem).1

theorem realize (pos : 0<d) (hd : h+d=n) (a : w ∈ Icc 1 (h+1))
    (b : u ∈ Icc 1 (n+1)) (r : Hit d w u) :
    basis n h (w,u) ∈ single 0 (profile n h) := by
  obtain ⟨y,hy⟩ := omit_exists b
  let W : Fin (n+1) → ℕ := Fin.cons (nodeWord h w) (fun i => nodeWord n (y i))
  have e : W 0=nodeWord h w := by simp [W]
  have f (i : Fin n) : W i.succ=nodeWord n (y i) := by simp [W]
  have labels (i) : wt (W i)=raised 0 (profile n h) i := by
    cases i using Fin.cases with
    | zero => simp [e,weight a,raised,profile]
    | succ i => simp [f,weight (mem_erase.mp (hy.rest i)).2,raised,profile]
  have top (i) : wt (W i)<0+(n+1) := by
    rw [labels,raised]
    cases i using Fin.cases <;> simp only [profile,Fin.cons_zero,Fin.cons_succ] <;> omega
  have d2 := int_unit ((test hy pos hd a e f).mpr r)
  rw [back_square _ top] at d2
  rw [← coded hy e f]
  refine ⟨⟨W,d2,labels,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  cases i using Fin.cases with
  | zero => rw [e];exact letter_small _ _
  | succ i => rw [f];exact letter_small _ _

theorem complete (pos : 0<d) (hd : h+d=n) {S} (good : S ∈ single 0 (profile n h)) :
    ∃ w ∈ Icc 1 (h+1), ∃ u ∈ Icc 1 (n+1), Hit d w u ∧ S=basis n h (w,u) := by
  obtain ⟨⟨W,det,labels,rfl⟩,sm⟩ := good
  have small (i) := sm _ (mem_image_of_mem W (mem_univ i))
  have top (i) : wt (W i)<0+(n+1) := by
    rw [labels,raised]
    cases i using Fin.cases <;> simp only [profile,Fin.cons_zero,Fin.cons_succ] <;> omega
  obtain ⟨w,a,e⟩ := extract (h:=h) (small 0) (by simp [labels,raised,profile])
  have high (i : Fin n) := extract (h:=n) (small i.succ) (by simp [labels,raised,profile])
  choose y py f using high
  have unit := backwards_unit det top
  have inj : Function.Injective y := by
    intro i j eq
    by_contra ne
    have row : backwards 0 W i.succ=backwards 0 W j.succ := by
      funext t
      rw [code_top _ (py i) (f i),code_top _ (py j) (f j),eq]
    rw [Matrix.det_zero_of_row_eq (fun x => ne (Fin.succ_injective _ x)) row] at unit
    norm_num at unit
  obtain ⟨u,hy⟩ := find_omission inj py
  exact ⟨w,a,u,hy.mem,(test hy pos hd a e f).mp (abs_unit unit),coded hy e f⟩

end WordBases.Pieces.WindowPoly.Edge
