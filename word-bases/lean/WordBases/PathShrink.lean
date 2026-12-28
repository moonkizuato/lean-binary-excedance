module
public import WordBases.PathExpand

/-! Contraction is the inverse of insertion even at the lower boundary.
The index of the gap is determined by the two lists. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

variable {y : Fin (k+1) → ℕ} {t : Fin k → ℕ}

theorem end_of_gap (pos : 0<a) (l : lengthAt y r=a) :
    y r=prev y r+a := by unfold lengthAt at l;omega

theorem start_pos (hi : Bounded n y) (r : Fin (k+1)) :
    floorAt r ≤ prev y r := by
  cases r using Fin.cases with
  | zero => simp [floorAt]
  | succ i => simpa [floorAt,prev] using (mem_Icc.mp (hi i.castSucc)).1

theorem Fits.after_cut (f : Fits y t r) (hy : StrictMono y)
    (hi : Bounded n y) (ht : Bounded (n-1) t) (p : 0<a) (l : lengthAt y r=a)
    (i : Fin k) : floorAt r+move r a i ≤ t i := by
  rcases lt_or_gt_of_ne (Fin.succAbove_ne r i) with lt|gt
  · have := (mem_Icc.mp (ht i)).1
    rw [move_lt lt,floorAt]
    split <;> omega
  have u := (prev_iff hy).mp (mem_Ico.mp (f i)).1 _ gt
  rw [move_gt gt]
  have := end_of_gap p l
  have := start_pos hi r
  omega

theorem before_contract (y : Fin (k+1) → ℕ) (r : Fin (k+1)) (a : ℕ) :
    before (fun j => y (r.succAbove j)-move r a j) r=prev y r := by
  cases r using Fin.cases with
  | zero => simp [before,prev]
  | succ i =>
    have lt := Fin.castSucc_lt_succ (i:=i)
    simp only [before,Fin.cons_succ,prev,Fin.succAbove_of_castSucc_lt _ _ lt,move,
      ite_eq_left lt,Nat.sub_zero]

theorem contract (hy : StrictMono y) (hi : Bounded n y) (ht : Bounded (n-1) t)
    (p : 0<a) (f : Fits y t r) (l : lengthAt y r=a) :
    ∃ x b, Chain (floorAt r) (n-a) x b ∧ ends r a b=y ∧ cuts r a x=t := by
  let x := fun j => t j-move r a j
  let b := fun j => y (r.succAbove j)-move r a j
  have gap := end_of_gap p l
  have lb := f.after_cut hy hi ht p l
  have top (i) := (mem_Ico.mp (f i)).2
  have high (i) := (mem_Icc.mp (hi i)).2
  have sat : Chain (floorAt r) (n-a) x b := by
    constructor
    · intro i
      have := lb i
      dsimp only [x]
      omega
    · intro i
      have := lb i
      have := top i
      dsimp only [x,b]
      omega
    · intro i
      dsimp only [b]
      rcases lt_or_gt_of_ne (Fin.succAbove_ne r i) with lt|gt
      · rw [move_lt lt]
        have := (prev_iff hy).mp (le_refl (prev y r)) _ lt
        have := high r
        omega
      rw [move_gt gt]
      exact Nat.sub_le_sub_right (high _) _
    intro i j ij
    dsimp only [x,b]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne r i) with lt|gt
    · rw [move_lt lt]
      rcases lt_or_gt_of_ne (Fin.succAbove_ne r j) with u|v
      · rw [move_lt u]
        exact Nat.sub_le_sub_right
          ((prev_iff hy).mp (mem_Ico.mp (f j)).1 _ (Fin.strictMono_succAbove r ij)) _
      rw [move_gt v]
      have := (prev_iff hy).mp (le_refl (prev y r)) _ lt
      have := (prev_iff hy).mp (mem_Ico.mp (f j)).1 _ v
      omega
    rw [move_gt gt,move_gt (gt.trans (Fin.strictMono_succAbove r ij))]
    exact Nat.sub_le_sub_right
      ((prev_iff hy).mp (mem_Ico.mp (f j)).1 _ (Fin.strictMono_succAbove r ij)) _
  refine ⟨x,b,sat,?_,?_⟩
  · funext i
    cases i using Fin.succAboveCases r with
    | x => rw [ends_gap,show before b r=prev y r from before_contract _ _ _,← gap]
    | p j =>
      rw [ends_other]
      exact Nat.sub_add_cancel (by have := lb j;have := top j;omega)
  funext i
  exact Nat.sub_add_cancel (by have := lb i;omega)

theorem expand_inj {s : Fin (k+1)} {u v : Fin k → ℕ}
    (h : Chain L M x b) (g : Chain (floorAt s) M u v) (p : 0<a)
    (eq : (ends r a b,cuts r a x)=(ends s a v,cuts s a u)) :
    r=s ∧ x=u ∧ b=v := by
  obtain ⟨eb,ex⟩ := Prod.mk.inj eq
  have fs := g.fits s p
  rw [← eb,← ex] at fs
  have rs := Fits.unique (h.ends_strict r p) (h.fits r p) fs
  subst s
  refine ⟨rfl,funext fun i => Nat.add_right_cancel (congrFun ex i),?_⟩
  funext i
  have e := congrFun eb (r.succAbove i)
  rw [ends_other,ends_other] at e
  exact Nat.add_right_cancel e

end WordBases.Pieces.WindowPoly.Path
