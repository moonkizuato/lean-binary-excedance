module
public import WordBases.TwoHoles

/-! Exact volume of the heavy rows in terms of the two missing indices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def deltaRow (d : ℕ) (j : Fin n) : ℤ := if j.val+1=d then 1 else 0

theorem cap_det (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : A 0=deltaRow (n+1)) :
    A.det.natAbs=(A.submatrix Fin.succ Fin.castSucc).det.natAbs := by
  rw [Matrix.det_succ_row_zero,sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · simp [h,deltaRow,Int.natAbs_mul,Int.natAbs_pow]
  intro j _ ne
  have l : j.val≠n := fun t => ne (Fin.ext t)
  simp [h,deltaRow,l]

theorem response_delta {d : ℕ} (p : 1≤d) (h : d≤n) (t : ℕ) :
    response (deltaRow (n:=n) d) t=signedNode t d := by
  let j : Fin n := ⟨d-1,by omega⟩
  have e : j.val+1=d := Nat.sub_add_cancel p
  rw [response,sum_eq_single_of_mem j (mem_univ _)]
  · simp [deltaRow,e]
  intro i _ ne
  simp [deltaRow,show i.val+1≠d from fun g => ne (Fin.ext (by omega))]

def twoCaps (k : Fin n → ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ :=
  Matrix.of (Fin.cons (deltaRow (n+2))
    (Fin.cons (deltaRow (n+1)) (fun i j => nextColumn k j.val i)))

theorem cap_volume (k : Fin n → ℕ) :
    (twoCaps k).det.natAbs = volume k := by
  rw [cap_det _ (by funext j;simp only [twoCaps,Matrix.of_apply,Fin.cons_zero])]
  rw [cap_det _ (by funext i;simp [twoCaps,deltaRow])]
  rfl

theorem missing_volume {k : Fin n → ℕ} {a b : ℕ} (h : Missing k a b) :
    volume k=(((n+2).choose a:ℤ)*((n+1).choose b:ℤ)-
              ((n+2).choose b:ℤ)*((n+1).choose a:ℤ)).natAbs := by
  rw [← cap_volume,missing_det h _ (by intro i j;simp [twoCaps])]
  have u : twoCaps k 0=deltaRow (n+2) := by funext j;simp only [twoCaps,Matrix.of_apply,Fin.cons_zero]
  have v : twoCaps k (Fin.succ 0)=deltaRow (n+1) := by funext j;simp only [twoCaps,Matrix.of_apply,Fin.cons_succ,Fin.cons_zero]
  rw [u,v,pairEval,response_delta (by omega) (le_refl _) a,response_delta (by omega) (le_refl _) b,
    response_delta (by omega) (Nat.le_succ (n+1)) a,response_delta (by omega) (Nat.le_succ (n+1)) b]
  unfold signedNode
  rw [show ∀ x y u v a b : ℤ, x*u*(y*v)-x*a*(y*b)=x*y*(u*v-a*b) from
    fun _ _ _ _ _ _ => by ring]
  simp [Int.natAbs_mul]

private theorem next_choose {d a : ℕ} (ha : a≤d+1) :
    ((d:ℤ)+1)*(d.choose a:ℤ)=((d:ℤ)+1-a)*((d+1).choose a:ℤ) := by
  have t := congrArg (fun u : ℕ => (u:ℤ)) (Nat.choose_mul_succ_eq d a)
  simp only [Nat.cast_mul,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one] at t
  rw [mul_comm,t,mul_comm]

theorem missing_product {k : Fin n → ℕ} {a b : ℕ} (h : Missing k a b) :
    (n+2)*volume k=(b-a)*(n+2).choose a*(n+2).choose b := by
  have p := next_choose (d:=n+1) h.bound
  have q := next_choose (d:=n+1) (h.lt.le.trans h.bound)
  have e : (↑(n+2):ℤ)*(((n+2).choose a:ℤ)*((n+1).choose b:ℤ)-
      ((n+2).choose b:ℤ)*((n+1).choose a:ℤ)) =
      -((↑(b-a):ℤ)*((n+2).choose a:ℤ)*((n+2).choose b:ℤ)) := by
    rw [Nat.cast_sub h.lt.le,show (↑(n+2):ℤ)=(↑(n+1):ℤ)+1 by push_cast;ring,mul_sub,
      mul_left_comm _ ((n+2).choose a:ℤ),mul_left_comm _ ((n+2).choose b:ℤ),p,q]
    ring
  rw [missing_volume h]
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] using congrArg Int.natAbs e

end WordBases.Pieces.WindowPoly
