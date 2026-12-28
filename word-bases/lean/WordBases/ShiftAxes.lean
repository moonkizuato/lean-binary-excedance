module
public import WordBases.PathPool

/-! The slope and edge coordinates in any ambient width. High-order
coordinate rows give signed binomial rows on the unused edges. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

def coeff (a t : ℕ) : ℤ := (-1:ℤ)^a * (a.choose t:ℤ) * (-1:ℤ)^t

theorem coeff_abs (a t : ℕ) : (coeff a t).natAbs=a.choose t := by
  simp [coeff,Int.natAbs_mul,Int.natAbs_pow]

def entry (a t : ℕ) : ℤ :=
  if t=0 then (if a=0 then 1 else 0) else coeff a t

def axes (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => entry i.val j.val

theorem axes_det (n : ℕ) : (axes n).det=1 := by
  rw [axes,lower_det entry]
  · apply prod_eq_one
    intro i _
    unfold entry
    split
    · simp_all
    simp [coeff,← mul_pow]
  intro a t h
  simp [entry,show t≠0 by omega,coeff,Nat.choose_eq_zero_of_lt h]

def step (w a : ℕ) : ℤ := (w.choose a:ℤ) - if a=0 then 1 else 0

theorem step_axes (p : w ∈ Icc 1 n) (j : Fin (n+1)) :
    (∑ i : Fin (n+1), step w i.val * axes (n+1) i j) = if w=j.val then 1 else 0 := by
  have h := mem_Icc.mp p
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [step,axes,entry,show w≠0 by omega]
  | succ j =>
    let g (i : Fin n) := i.val+1
    let x : Fin n := ⟨w-1,by omega⟩
    have gx : g x = w := by unfold g x;simp only;omega
    have r := inverse_node g (by intro i;unfold g;omega)
      (fun i l e => Fin.ext (Nat.add_right_cancel e))
    have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A x j) r
    rw [Matrix.mul_apply,Matrix.one_apply] at e
    have iff : x=j ↔ w=j.val+1 := by
      rw [← gx];simp [g,Fin.ext_iff]
    simp only [iff,of_apply,pivotMap,signedNode,gx] at e
    simpa [step,axes,entry,coeff,g] using e

theorem point_axes (p : w ∈ Icc 1 (n+1)) (j : Fin (n+1)) :
    (∑ i : Fin (n+1), (w.choose (i.val+1):ℤ) * axes (n+1) i j) = ramp w j.val := by
  have h := mem_Icc.mp p
  have base : (∑ i : Fin (n+1), (if i.val=0 then (1:ℤ) else 0) * axes (n+1) i j)
      = if j.val=0 then 1 else 0 := by
    rw [Fin.sum_univ_succ]
    simp [axes,entry,coeff]
    split
    · rfl
    have z : 0<j.val := Nat.pos_of_ne_zero fun e => by
      have : j=0 := Fin.ext e;contradiction
    simp [Nat.choose_eq_zero_of_lt z]
  induction w with
  | zero => omega
  | succ w ih =>
    have change_row (i : Fin (n+1)) :
        ((w+1).choose (i.val+1):ℤ) = (w.choose (i.val+1):ℤ) +
          step w i.val + (if i.val=0 then 1 else 0) := by
      rw [Nat.choose_succ_succ']
      unfold step
      push_cast
      ring
    simp only [change_row,add_mul,sum_add_distrib,base]
    by_cases z : w=0
    · subst w
      simp [step,ramp,show ∀ x : ℕ, ((0:ℕ).choose x:ℤ) = if x=0 then 1 else 0 by
        intro x;cases x <;> simp]
    rw [ih (mem_Icc.mpr (by omega)) (by omega),step_axes (mem_Icc.mpr (by omega))]
    unfold ramp
    split_ifs <;> omega

end WordBases.Pieces.WindowPoly.Path.Shift
