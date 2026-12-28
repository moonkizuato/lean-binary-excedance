module
public import WordBases.ShiftDoubleAll

/-! One heavy word leaves a square positive Pascal block. The only
unit list at any offset comes from the unique initial list. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {v : Fin 1 → ℕ}

theorem single_det (lo : Bounded (q+(0+m)) e) (hi : Bounded (q+(0+m)+1) v) :
    (Tiles.diagonal m (liftWords m e v)).det.natAbs = v 0 * volume (fun i => e i-1) := by
  rw [label_det lo hi]
  let A : Matrix (Fin (q+1)) (Fin (q+1)) ℤ := Matrix.of fun i j => labels e v i j.val
  have minor : A.submatrix (Fin.last q).succAbove Fin.succ =
      pascalWindow (fun i => e i-1) := by
    ext i j
    have pos := mem_Icc.mp (lo i)
    rw [submatrix_apply,Fin.succAbove_last_apply]
    change labels e v (i.castAdd 1) j.succ.val=_
    simp [labels,step,pascalWindow,show e i-1+1=e i by omega]
  change A.det.natAbs=_
  rw [Matrix.det_succ_column_zero,sum_eq_single_of_mem (Fin.last q) (mem_univ _)]
  · have a : A (Fin.last q) 0=(v 0:ℤ) := by
      change labels e v (Fin.natAdd q 0) 0=_
      simp [labels]
    rw [a,minor,Int.natAbs_mul,Int.natAbs_mul]
    simp [volume,Int.natAbs_pow]
  intro i _ ne
  obtain ⟨r,rfl⟩ := Fin.exists_castSucc_eq.mpr ne
  have h : A r.castSucc 0=0 := by
    change labels e v (r.castAdd 1) 0=_
    simp [labels,step]
  rw [h,mul_zero,zero_mul]

theorem single_none (m q : ℕ) : added m q 0=∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro S ⟨mem,bad⟩
  obtain ⟨e,v,t,h,_,_,hi,eq,d⟩ := coordinates mem
  rw [← eq] at bad
  apply bad (inherited h.edge hi d _)
  rw [single_det h.edge hi] at d
  have d1 : v 0=1 := Nat.eq_one_of_dvd_one ⟨_,d.symm⟩
  rw [d1,one_mul] at d
  rintro (⟨i,f⟩|⟨i,f⟩)
  · have pos (i) := mem_Icc.mp (h.edge i)
    have inj : Function.Injective (fun i => e i-1) := by
      intro x y ex
      have := pos x;have := pos y
      exact h.einj (by dsimp at ex;omega)
    have z := volume_bounds_node inj i
    simp only [d,show e i-1+1=e i by have := pos i;omega] at z
    have u := Nat.choose_pos (show q≤e i by omega)
    have b := Nat.choose_eq_one_iff.mp (show (e i).choose q=1 by omega)
    have := i.isLt
    omega
  have : i=0 := Fin.ext (by simp)
  rw [this] at f
  omega

theorem single_all (m q : ℕ) : single m (profile q 0)=(up^[m]) '' single 0 (profile q 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : single (m+1) (profile q 0)=up '' single m (profile q 0) := by
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp (single_none m q)) (single_lift (cap q 0) m)
    rw [e,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem single_one (m q : ℕ) : (single m (profile q 0)).ncard=1 := by
  rw [single_all,(up_injective.iterate m).injOn.ncard_image,initial];simp

end WordBases.Pieces.WindowPoly.Path.Shift
