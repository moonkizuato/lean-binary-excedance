module
public import WordBases.SpareGrid

/-! All degree bounds up to the size of the interpolation set. One more
degree suffices for the first exception, at the two nodes 0 and 6. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

open Polynomial
variable {D : ℕ} {S T : Finset ℤ}

theorem Interpolates.linear (h : S.Nonempty) (a : Interpolates S D) (small : D≤1) :
    S.max' h-S.min' h≤D := by
  let b := S.min' h
  let u := S.max' h
  have bu : b≤u := S.min'_le _ (S.max'_mem h)
  by_cases same : b=u
  · change u-b≤D
    omega
  obtain ⟨P,g,v,e⟩ := a (fun z => if z=u then 1 else 0)
  let Q := P.comp (X-C ((-b:ℤ):ℚ))
  have deg : Q.natDegree≤D := by unfold Q;rwa [natDegree_comp,natDegree_X_sub_C,mul_one]
  let m := (u-b).toNat
  have em : (m:ℤ)=u-b := by unfold m;omega
  have z : Q.eval 0=0 := by
    have t := e b (S.min'_mem h)
    simpa [Q,eval_comp,same] using t
  have w : Q.eval (m:ℚ)=1 := by
    have t := e u (S.max'_mem h)
    have eq : (m:ℚ)-((-b:ℤ):ℚ)=u := by
      have := congrArg (Int.cast : ℤ → ℚ) em
      push_cast at *
      linarith
    unfold Q
    rw [eval_comp,eval_sub,eval_X,eval_C,eq]
    simpa using t
  obtain ⟨c,hc⟩ := (v.translate (-b)).differences 1 0
  change (fwdDiff 1)^[1] Q.eval ((0:ℤ):ℚ)=(c:ℚ) at hc
  rw [Int.cast_zero] at hc
  have d := evaluate_newton (n:=0) (deg.trans small) m
  rw [w,z,zero_add,Fin.sum_univ_one,Fin.val_zero,zero_add,Nat.choose_one_right,hc] at d
  have prod : 1=(m:ℤ)*c := by exact_mod_cast d
  have one : m=1 := by
    have j := Int.natAbs_dvd_natAbs.mpr (show (m:ℤ) ∣ 1 from ⟨c,prod⟩)
    simpa using Nat.eq_one_of_dvd_one j
  change u-b≤D
  by_cases p : D=0
  · have zero := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (P:=Q) (n:=1) (by omega)
    rw [zero] at hc
    have cz : c=0 := by simpa using hc.symm
    rw [cz,mul_zero] at prod
    contradiction
  omega

theorem degree_iff (S : Finset ℤ) (h : S.Nonempty) (small : D ≤ #S) :
    Interpolates S D ↔ S.max' h-S.min' h≤D := by
  refine ⟨fun a => ?_,interpolate_short S h⟩
  by_cases lo : D≤1
  · exact Interpolates.linear h a lo
  let ends := ({S.min' h,S.max' h} : Finset ℤ)
  have sub : ends ⊆ S := insert_subset (S.min'_mem h) (singleton_subset_iff.mpr (S.max'_mem h))
  have low : #ends≤D := by
    have e := card_insert_le (S.min' h) ({S.max' h} : Finset ℤ)
    rw [card_singleton] at e
    exact e.trans (by omega)
  obtain ⟨T,b,c,d⟩ := exists_subsuperset_card_eq sub low small
  have l : S.min' h ∈ T := b (mem_insert_self _ _)
  have r : S.max' h ∈ T := b (mem_insert_of_mem (mem_singleton_self _))
  have nt : T.Nonempty := ⟨_,l⟩
  have key := (interpolation_iff _ nt).mp (a.weaken c d.ge)
  have := T.min'_le _ l
  have := T.le_max' _ r
  omega

theorem beyond : Interpolates ({0,6} : Finset ℤ) 3 := by
  intro f
  let d := f 6-f 0
  let c : Fin (2+1) → ℤ := ![d,d,-d]
  refine ⟨buildPoly (f 0) c,build_degree _ _,build_integral _ _,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · simpa using build_origin (f 0) c
  have e : (buildPoly (f 0) c).eval ((6:ℕ):ℚ)=(f 6:ℚ) := by
    rw [buildPoly,eval_add,eval_C,eval_finsetSum,Fin.sum_univ_three]
    simp only [eval_mul,eval_C,falling_nat]
    norm_num [c,Fin.val_one,Fin.val_zero,d,show Nat.choose 6 2=15 by decide,
      show Nat.choose 6 3=20 by decide]
    ring
  simpa using e

end WordBases.Pieces.WindowPoly.Spare
