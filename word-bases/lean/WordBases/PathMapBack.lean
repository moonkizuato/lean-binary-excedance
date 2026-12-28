module
public import WordBases.PathMapForward

/-! Recover the cumulative widths and distances. The domain correction is
the last positive displacement. The image correction is the first one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

def walk (d e : Fin k → ℕ) (i) := e i-credit d e

def drift (r : Fin (k+1)) (d e : Fin k → ℕ) (i) :=
  d i+bonus r (adjustment r d e) i-walk d e i

theorem Contraction.credit_lt (h : Contraction M d e) (i) : credit d e < e i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have := mem_Icc.mp (h.dom 0)
    have := mem_Icc.mp (h.ran 0)
    have := h.image.monotone (Fin.zero_le i)
    rw [credit,first_at,first_at]
    omega

theorem Contraction.covers (h : Contraction M d e) (i) : e i≤d i+credit d e := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have := h.short _ i (Fin.zero_le i)
    rw [credit,first_at,first_at]
    omega

theorem RightAt.credit_zero (a : RightAt d e 0) : credit d e=0 := by
  cases k with
  | zero => simp [credit,first]
  | succ k =>
    have nh := (a 0).not.mpr (Fin.not_lt_zero _)
    rw [credit,first_at,first_at]
    omega

theorem RightAt.credit_pos (a : RightAt d e r) (pos : r≠0) : 0<credit d e := by
  cases k with
  | zero => omega
  | succ k =>
    have yes := (a 0).mpr (by rw [Fin.castSucc_zero];exact Fin.pos_of_ne_zero pos)
    rw [credit,first_at,first_at]
    omega

theorem RightAt.adjust_pos {j : Fin k} (a : RightAt d e j.succ) :
    0 < adjustment j.succ d e := by
  have := (a j).mpr (Fin.castSucc_lt_succ (i:=j))
  rw [adjustment,before,before,Fin.cons_succ,Fin.cons_succ]
  omega

theorem RightAt.last_move (a : RightAt d e r) (h : Contraction M d e) {i : Fin k}
    (lt : i.castSucc < r) :
    0 < adjustment r d e ∧ d i+adjustment r d e≤e i := by
  cases r using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ lt).elim
  | succ j =>
    have le : i≤j := by
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at lt
      omega
    have := h.short i j le
    have p := a.adjust_pos
    rw [adjustment,before,before,Fin.cons_succ,Fin.cons_succ] at p ⊢
    omega

theorem RightAt.distances (a : RightAt d e r) (h : Contraction M d e) :
    Distances (floorAt r) M (walk d e) (drift r d e) := by
  constructor
  · intro i
    have := h.credit_lt i
    rw [walk]
    omega
  · intro i j ij
    have := h.image ij
    have := h.credit_lt i
    unfold walk
    omega
  · intro i
    have := h.covers i
    have := h.credit_lt i
    rw [drift,walk,bonus,floorAt]
    by_cases z : r=0
    · rw [ite_eq_left z];omega
    rw [ite_eq_right z]
    split
    · rename_i lt
      have := a.last_move h lt
      omega
    rename_i ge
    have := a.credit_pos z
    have := (a i).not.mpr ge
    omega
  · intro i j ij
    have t := h.short i j ij
    have li := h.credit_lt i
    have lj := h.credit_lt j
    have le : i.castSucc ≤ j.castSucc := by simpa
    unfold drift bonus walk
    split_ifs with u v
    · omega
    · have := a.last_move h u
      have := (a j).not.mpr v
      omega
    · omega
    omega
  intro i
  have := h.covers i
  have := h.credit_lt i
  have := mem_Icc.mp (h.dom i)
  have := mem_Icc.mp (h.ran i)
  rw [drift,walk,bonus]
  split
  · rename_i lt
    have := a.last_move h lt
    omega
  omega

theorem Distances.undo (h : Distances L M p g) (r : Fin (k+1)) :
    walk (inputs r p g) (outputs r p g)=p ∧
      drift r (inputs r p g) (outputs r p g)=g := by
  have b : walk (inputs r p g) (outputs r p g)=p := by
    funext i
    rw [walk,credit_eq,outputs,Nat.add_sub_cancel]
  refine ⟨b,?_⟩
  funext i
  rw [drift,b,h.adjust,inputs]
  have := h.bonus_le r i
  omega

theorem RightAt.drift_at (a : RightAt d e r) (h : Contraction M d e) :
    before (drift r d e) r=credit d e := by
  cases r using Fin.cases with
  | zero => rw [before,Fin.cons_zero,a.credit_zero]
  | succ j =>
    have := h.credit_lt j
    have := (a j).mpr (Fin.castSucc_lt_succ (i:=j))
    simp only [before,Fin.cons_succ,drift,walk,bonus,adjustment,Fin.castSucc_lt_succ,ite_true]
    omega

theorem RightAt.drift_first (a : RightAt d e r) (h : Contraction M d e) (i) :
    bonus r (first (drift r d e)) i=bonus r (adjustment r d e) i := by
  by_cases e0 : r=0
  · simp [e0,bonus]
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have y := (a 0).mpr (by rw [Fin.castSucc_zero];exact Fin.pos_of_ne_zero e0)
    have u := h.credit_lt 0
    have eq : first (drift r d e)=adjustment r d e := by
      rw [first_at,drift,bonus,Fin.castSucc_zero,ite_eq_left (Fin.pos_of_ne_zero e0),walk,
        credit,first_at,first_at]
      omega
    rw [eq]

theorem RightAt.redo (a : RightAt d e r) (h : Contraction M d e) :
    inputs r (walk d e) (drift r d e)=d ∧ outputs r (walk d e) (drift r d e)=e := by
  constructor <;> funext i <;> have l := h.credit_lt i
  · rw [inputs,a.drift_first h,drift,walk]
    have := h.covers i
    omega
  rw [outputs,a.drift_at h,walk]
  omega

end WordBases.Pieces.WindowPoly.Path
