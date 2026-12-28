module
public import WordBases.HoleBound

/-! Responses of a weight-two row. Its node w is the number of ones
before the zero plus one, with w=1 for a pure word. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def lowRow (n w : ℕ) (j : Fin (n+3)) : ℤ :=
  if j.val=n then (w:ℤ) else if j.val=n+1 then (w.choose 2:ℤ)
  else if j.val=n+2 then (w.choose 3:ℤ) else 0

def entry (n w a : ℕ) : ℤ :=
  (w:ℤ)*((n+1).choose a:ℤ) - (w.choose 2:ℤ)*((n+2).choose a:ℤ) +
  (w.choose 3:ℤ)*((n+3).choose a:ℤ)

theorem response_low (n w a : ℕ) :
    response (lowRow n w) a=(-1:ℤ)^(n+1)*entry n w a := by
  rw [response,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have z (i : Fin n) : lowRow n w i.castSucc.castSucc.castSucc=0 := by
    simp only [lowRow,Fin.val_castSucc];split_ifs <;> omega
  simp only [z,zero_mul,sum_const_zero,zero_add]
  simp only [lowRow,Fin.val_castSucc,Fin.val_last,
    ite_true,ite_eq_right (show n+1≠n by omega),
    ite_eq_right (show n+2≠n by omega),ite_eq_right (show n+2≠n+1 by omega),
    signedNode,entry,pow_succ]
  ring

def monoScore (n w a b : ℕ) : ℤ :=
  ((n+4).choose a:ℤ)*entry n w b-((n+4).choose b:ℤ)*entry n w a

def doubleScore (n u v a b : ℕ) : ℤ :=
  entry n u a*entry n v b-entry n u b*entry n v a

def lifted (n w : ℕ) (j : Fin (n+4)) : ℤ :=
  if h : j.val<n+3 then lowRow n w ⟨j.val,h⟩ else 0

theorem response_lifted (n w a : ℕ) :
    response (lifted n w) a=(-1:ℤ)^(n+1)*entry n w a := by
  rw [← response_low,response,Fin.sum_univ_castSucc]
  simp [lifted,response]

theorem score_first {a b w : ℕ} {k : Fin (n+2) → ℕ} (h : Missing k a b)
    (A : Matrix (Fin (n+3)) (Fin (n+3)) ℤ) (u : A 0=lowRow n w)
    (v : ∀ i j, A i.succ j=nextColumn k j.val i) :
    A.det.natAbs=(monoScore n w a b).natAbs := by
  let M : Matrix (Fin (n+4)) (Fin (n+4)) ℤ :=
    Matrix.of (Fin.cons (deltaRow (n+4))
      (Fin.cons (lifted n w) (fun i j => nextColumn k j.val i)))
  have hd : M 0=deltaRow (n+4) := by funext j;simp [M]
  have l : M (Fin.succ 0)=lifted n w := by
    funext j;simp only [M,Matrix.of_apply,Fin.cons_succ,Fin.cons_zero]
  have sm : M.submatrix Fin.succ Fin.castSucc=A := by
    ext i j
    rw [Matrix.submatrix_apply]
    cases i using Fin.cases with
    | zero => rw [l,u];simp [lifted]
    | succ i => rw [v];rfl
  have e := cap_det M hd
  rw [sm,missing_det h _ (by intro i j;rfl),l,hd,pairEval,response_lifted,response_lifted,
      response_delta (by omega) (le_refl _) a,response_delta (by omega) (le_refl _) b] at e
  rw [← e]
  have y : ∀ x y u v c d : ℤ, x*u*(y*v)-x*c*(y*d)=x*y*(u*v-c*d) := by intros;ring
  unfold signedNode
  rw [y]
  simp [monoScore,Int.natAbs_mul]

theorem score_second {a b u v : ℕ} {k : Fin (n+1) → ℕ} (h : Missing k a b)
    (A : Matrix (Fin (n+3)) (Fin (n+3)) ℤ)
    (p : A 0=lowRow n u) (q : A (Fin.succ 0)=lowRow n v)
    (t : ∀ (i : Fin (n+1)) j, A i.succ.succ j=nextColumn k j.val i) :
    A.det.natAbs=(doubleScore n u v a b).natAbs := by
  rw [missing_det h A t,p,q,pairEval,response_low,response_low,response_low,response_low]
  rw [show ∀ x y u v c d : ℤ, x*u*(y*v)-x*c*(y*d)=x*y*(u*v-c*d) from
    fun _ _ _ _ _ _ => by ring]
  simp [doubleScore,Int.natAbs_mul]

end WordBases.Pieces.WindowPoly
