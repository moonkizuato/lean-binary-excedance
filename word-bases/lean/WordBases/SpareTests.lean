module
public import WordBases.SpareShift

/-! Apply the column test twice. In the second test the maximal row is
forced to use the first column in every nonzero determinant summand. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {y : Fin n → ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem endpoint_bound (unit : A.det.natAbs=1) (c : ℕ) (f : Fin n → ℕ)
    (ok : ∀ σ : Equiv.Perm (Fin (n+1)), (∏ i, (A * shift c (n+1)) i (σ i))≠0 →
      ∀ i : Fin n, (f i:ℤ) ∣ (A * shift c (n+1)) i.succ (σ i.succ)) :
    ∏ i, f i ≤ (n+1).factorial := by
  let B := A * shift c (n+1)
  have d : (↑(∏ i, f i):ℤ) ∣ B.det := by
    rw [← det_transpose,det_apply',Nat.cast_prod]
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    simp only [transpose_apply]
    by_cases e : ∏ i, B i (σ i)=0
    · rw [e];exact dvd_zero _
    rw [Fin.prod_univ_succ]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ (fun i _ => ok σ e i)) _
  have dd := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_natCast,show B=A * _ from rfl,det_mul,Int.natAbs_mul,shift_det,unit,
    Int.natAbs_natCast,one_mul] at dd
  exact Nat.le_of_dvd (Nat.factorial_pos _) dd

theorem Rows.left (h : Rows A y) (unit : A.det.natAbs=1) :
    ∏ i, y i ≤ (n+1).factorial := by
  apply endpoint_bound unit 0
  intro σ _ i
  cases σ i.succ using Fin.cases
  · rw [h.shift_zero]
  rw [h.shift_step,Nat.cast_zero,sub_zero]
  exact dvd_mul_right _ _

theorem Rows.right (h : Rows A y) (unit : A.det.natAbs=1) (cap : ∀ i, y i≤M)
    (inj : Function.Injective y) (last : ∃ i, y i=M) :
    ∏ i, reflect M (y i) ≤ (n+1).factorial := by
  obtain ⟨r,e⟩ := last
  apply endpoint_bound unit M
  intro σ ne i
  have pivot : σ r.succ=0 := by
    have nz := (prod_ne_zero_iff.mp ne) r.succ (mem_univ _)
    by_contra no
    obtain ⟨j,eq⟩ := Fin.exists_succ_eq_of_ne_zero no
    rw [← eq,h.shift_step,e,sub_self,zero_mul] at nz
    exact nz rfl
  by_cases same : i=r
  · rw [same,pivot,h.shift_zero,reflect,e,ite_eq_left rfl]
  have pos : σ i.succ≠0 := fun a =>
    same (Fin.succ_injective _ (σ.injective (a.trans pivot.symm)))
  obtain ⟨j,eq⟩ := Fin.exists_succ_eq_of_ne_zero pos
  have d : y i≠M := fun c => same (inj (c.trans e.symm))
  rw [← eq,h.shift_step,reflect,ite_eq_right d,Nat.cast_sub (cap i)]
  exact dvd_mul_of_dvd_left ⟨-1,by ring⟩ _

theorem Rows.injective (h : Rows A y) (unit : A.det.natAbs=1) : Function.Injective y := by
  intro i j eq
  by_contra ne
  have r : A i.succ=A j.succ := funext fun l => by rw [h,h,eq]
  rw [det_zero_of_row_eq (fun e => ne (Fin.succ_injective _ e)) r] at unit
  norm_num at unit

theorem Rows.span (h : Rows A y) (unit : A.det.natAbs=1) (pos : ∀ i, 0<y i)
    (cap : ∀ i, y i≤M) (last : ∃ i, y i=M) : Span M y :=
  ⟨h.injective unit,fun i => mem_Icc.mpr ⟨pos i,cap i⟩,last,h.left unit,
    h.right unit cap (h.injective unit) last⟩

end WordBases.Pieces.WindowPoly.Spare
