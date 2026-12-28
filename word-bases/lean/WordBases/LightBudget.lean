module
public import WordBases.LightCells

/-! Removing the complete signed Pascal row costs at most two units of absolute coefficient mass per missing cut. The score is the exact remaining relation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {x y : Fin (k+1) → ℕ}

theorem mass_err (h : Chain 1 (n+1) x y) (eq : n=q+(k+1)) :
    mass (err x y) (range (n+1))≤2*(q+1) := by
  let A := univ.image x
  have sub : A ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((h.sep i).trans_le (h.high i))
  have cnt : #A=k+1 := by simp [A,card_image_of_injective _ (info h).1.injective]
  have one (j : ℕ) : (err x y j).natAbs + 2*(if j∈A then 1 else 0) = cells x y j+1 := by
    unfold err
    by_cases l : j∈A
    · rw [ite_eq_left l]
      obtain ⟨i,_,rfl⟩ := mem_image.mp l
      rw [cells_at h]
      have := gap_pos h i
      omega
    have miss (i) : x i ≠ j := fun e => l (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [l,cells_miss miss]
  have z := sum_congr (s₁:=range (n+1)) rfl (fun j _ => one j)
  have r : {j ∈ range (n+1) | j∈A}=A := by
    ext i
    exact mem_filter.trans ⟨And.right,fun l => ⟨sub l,l⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,r,cnt,all_cells h] at z
  simp only [Nat.cast_id,sum_const,card_range,smul_eq_mul,mul_one] at z
  have := h.high (Fin.last k)
  unfold mass
  omega

theorem before (h : Chain 1 (n+1) x y) :
    err x y 0= -1 := by
  have miss (i) : x i≠0 := by have := h.low i;omega
  simp [err,cells_miss miss]

theorem err_score (h : Chain 1 (n+1) x y) (hn : 0<n) :
    (∑ j ∈ range (n+1), err x y j * alt n j)=score n y x := by
  have z : (∑ j ∈ range (n+1), alt n j)=0 := by
    simpa [alt,hn.ne'] using (Int.alternating_sum_range_choose (n:=n))
  simp only [err,sub_mul,one_mul,sum_sub_distrib,z,sub_zero,cells,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have l := (h.sep i).trans_le (h.high i)
  simp [apply_ite,ite_mul,l]

def adjust (f : ℕ → ℤ) (z : ℤ) (j : ℕ) :=
  (-1:ℤ)^j*f j-(if j=0 then z else 0)

theorem adjust_zero (h : Chain 1 (n+1) x y) (hn : 0<n) :
    sumAt n (adjust (err x y) (score n y x)) (range (n+1))=0 := by
  unfold sumAt adjust
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,
    Nat.zero_lt_succ,ite_true,Nat.choose_zero_right,Nat.cast_one,mul_one]
  apply sub_eq_zero.mpr
  refine Eq.trans ?_ (err_score h hn)
  exact sum_congr rfl fun j _ => by unfold alt;ring

theorem adjust_bound (f : ℕ → ℤ) {z : ℤ} (hz : z.natAbs=1) (n) :
    mass (adjust f z) (range (n+1))≤mass f (range (n+1))+1 := by
  have l (j : ℕ) : (adjust f z j).natAbs ≤ (f j).natAbs+(if j=0 then 1 else 0) := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul]
    rcases neg_one_pow_eq_or ℤ j with r|r <;> by_cases e : j=0 <;> simp [r,hz,e]
  unfold mass
  apply le_trans (sum_le_sum (s:=range (n+1)) (fun j _ => l j))
  rw [sum_add_distrib]
  simp

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
