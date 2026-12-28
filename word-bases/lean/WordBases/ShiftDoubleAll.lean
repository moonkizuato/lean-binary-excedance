module
public import WordBases.ShiftDoubleBound

/-! Two heavy rows are stable from offset zero, independently of the
number of light rows. The count is the square of the number of possible omissions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


theorem external_value (h : u ∈ Icc 1 (n+1)) (r : n+2<b) :
    2≤(value (n+2) u b).natAbs := by
  have l := minimum h r.le
  have z := mul_le_mul_of_nonneg_right (show (1:ℤ)≤(b:ℤ)-(n+2:ℕ) by omega)
    (show (0:ℤ)≤(n+2:ℕ) by omega)
  rw [reconstruct (n+1)]
  by_cases small : n=0
  · have e : u=n+1 := by have := mem_Icc.mp h;omega
    have eq : sign (n+1) u=1 := by rw [e,sign,← mul_pow];simp
    rw [eq,one_mul];omega
  rcases Int.natAbs_eq_iff.mp (sign_abs (n+1) u) with e|e <;>
    rw [e] <;> simp only [Nat.cast_one,neg_mul,one_mul] <;> omega

theorem external (h : u ∈ Icc 1 (n+1)) (pa : 0<a) (ab : a<b) (r : n+2<b) :
    2≤(cross (n+2) u a b).natAbs := by
  by_cases ua : u<a
  · exact large h ua ab r
  have t := mem_Icc.mp h
  rw [cross,value_at h (y:=a) (mem_Icc.mpr (by omega)),ite_eq_right ua,mul_zero,sub_zero,
    Int.natAbs_mul,Int.natAbs_natCast]
  exact (external_value h r).trans (Nat.le_mul_of_pos_left _ pa)

theorem heavy_bound {e : Fin q → ℕ} {v : Fin 2 → ℕ}
    (lo : Bounded (q+(1+m)) e) (hi : Bounded (q+(1+m)+1) v) (hy : StrictMono v)
    (d : (Tiles.diagonal m (liftWords m e v)).det.natAbs=1) :
    Bounded (q+2) v := by
  obtain ⟨u,h⟩ := omission lo hi d
  rw [reduce lo hi,cross_det h] at d
  have ab := hy (show (0:Fin 2)<1 by decide)
  have pa := mem_Icc.mp (hi 0)
  have r : v 1 ≤ q+2 := by
    by_contra! rb
    have := external h.mem pa.1 ab rb
    omega
  intro i
  fin_cases i <;> simp <;> omega

theorem none (m q : ℕ) : added m q 1 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro S ⟨mem,bad⟩
  obtain ⟨e,v,t,h,_,hy,hi,eq,d⟩ := coordinates mem
  obtain ⟨u,g⟩ := omission h.edge hi d
  have b := heavy_bound h.edge hi hy d
  rw [← eq] at bad
  apply bad (inherited h.edge hi d _)
  rintro (⟨i,f⟩|⟨i,f⟩)
  · have := mem_Icc.mp (mem_erase.mp (g.rest i)).2
    omega
  have := mem_Icc.mp (b i)
  omega

theorem all_offsets (m q : ℕ) : single m (profile q 1)=(up^[m]) '' single 0 (profile q 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : single (m+1) (profile q 1)=up '' single m (profile q 1) := by
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp (none m q)) (single_lift (cap q 1) m)
    rw [e,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem count (m q : ℕ) : (single m (profile q 1)).ncard=(q+1)^2 := by
  rw [all_offsets,(up_injective.iterate m).injOn.ncard_image,initial]
  simp only [mul_one,show q+2-1=q+1 by omega,one_mul]
  rw [Nat.choose_succ_succ' (q+1) 1,Nat.choose_one_right]
  have eq := Nat.choose_succ_right_eq (q+1) 1
  rw [Nat.choose_one_right,show q+1-1=q by omega] at eq
  nlinarith

end WordBases.Pieces.WindowPoly.Path.Shift.Double
