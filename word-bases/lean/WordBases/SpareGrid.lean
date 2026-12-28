module
public import WordBases.SpareInterpolation

/-! Consecutive integer grids give the degree bound for every subset of a
short interval. The interpolation data are arbitrary functions on integers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

open Polynomial
variable {D : ℕ} {S T : Finset ℤ}

theorem Interpolates.weaken (h : Interpolates S n) (sub : T ⊆ S) (le : n≤D) :
    Interpolates T D := by
  intro f
  obtain ⟨P,hp,b,e⟩ := h f
  exact ⟨P,hp.trans le,b,fun t u => e _ (sub u)⟩

theorem grid (D : ℕ) (f : ℤ → ℤ) :
    ∃ P : ℚ[X], P.natDegree≤D ∧ IntegerValued P ∧
      ∀ t : ℕ, t≤D → P.eval (t:ℚ)=(f t:ℚ) := by
  cases D with
  | zero =>
    refine ⟨C (f 0:ℚ),by simp,fun z => ⟨_,eval_C⟩,?_⟩
    intro t e
    simp [show t=0 by omega]
  | succ n =>
    let y (i : Fin (n+1)) : ℕ := i.val+1
    let v := fun i => f (y i)-f 0
    let c := fun r => ∑ j, pivotMap y r j*v j
    have ok (i) : 0<y i ∧ y i≤n+1 := by unfold y;omega
    have inj : Function.Injective y := fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)
    have u := inverse_node y ok inj
    have right (i j) :
        ∑ r : Fin (n+1), ((y i).choose (r.val+1):ℤ)*pivotMap y r j =
          if i=j then 1 else 0 := by
      have e := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ => B i j) u
      simpa [Matrix.mul_apply,Matrix.one_apply] using e
    have prod (i) : ∑ r : Fin (n+1), ((y i).choose (r.val+1):ℤ)*c r=v i := by
      simp only [c,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul,right,ite_mul]
    refine ⟨buildPoly (f 0) c,build_degree _ _,build_integral _ _,?_⟩
    intro t le
    cases t with
    | zero => simpa using build_origin (f 0) c
    | succ t =>
      let i : Fin (n+1) := ⟨t,by omega⟩
      change (buildPoly (f 0) c).eval (y i:ℚ)=(f (y i):ℚ)
      have e := congrArg (Int.cast : ℤ → ℚ) (prod i)
      simp only [v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_sub] at e
      rw [buildPoly,eval_add,eval_C,eval_finsetSum]
      simp only [eval_mul,eval_C,falling_nat,e]
      ring

theorem interpolate_short (S : Finset ℤ) (h : S.Nonempty)
    (short : S.max' h-S.min' h≤D) : Interpolates S D := by
  intro f
  let b := S.min' h
  obtain ⟨P,a,t,r⟩ := grid D (fun x => f (b+x))
  refine ⟨P.comp (X-C (b:ℚ)),by rwa [natDegree_comp,natDegree_X_sub_C,mul_one],
    t.translate b,?_⟩
  intro i hi
  have l : b ≤ i := S.min'_le _ hi
  have u := S.le_max' _ hi
  let j := (i-b).toNat
  have e : b+j=i := by unfold j;omega
  have cap : j≤D := by unfold b at e;omega
  rw [eval_comp,eval_sub,eval_X,eval_C,show (i:ℚ)-(b:ℚ)=(j:ℚ) by
    rw [← e];push_cast;ring,r j cap,e]

end WordBases.Pieces.WindowPoly.Spare
