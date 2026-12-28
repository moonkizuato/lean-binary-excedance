module
public import WordBases.FoldPairActive

/-! The largest ordered decomposition count is attained exactly by the constant vector of twos. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

theorem bound (v : List ℕ) : Bound v := by
  induction v with
  | nil =>
    constructor
    · intro i a b
      rw [ways]
      split
      next e =>
        obtain ⟨rfl,rfl⟩ := e
        simp [cap,jac]
      · exact Nat.zero_le _
    · intro i a b h _
      rw [ways,ite_eq_right (by omega)]
      exact jac_pos _
  | cons w v ih =>
    constructor
    · intro i a b
      rw [List.length_cons]
      by_cases e : i<max a b
      · exact blocked ih e
      rw [show max a b-i=0 by omega,cap_zero]
      exact (active ih (by omega : a ≤ i) (by omega : b ≤ i) w).1
    · intro i a b ne ev
      rw [List.length_cons] at ev ⊢
      by_cases e : i<max a b
      · exact lt_of_le_of_lt ((blocked (w:=w) ih e).trans (cap_mono (by omega))) (cap_strict ev)
      have z := active ih (by omega : a ≤ i) (by omega : b ≤ i) w
      exact lt_of_le_of_ne z.1 (fun eq => ne ((z.2 eq).2.1 ev))

theorem at_peak (i : ℕ) (v : List ℕ) (e : ways i i i v=jac v.length) :
    v=List.replicate v.length 2 := by
  induction v generalizing i with
  | nil => rfl
  | cons w v ih =>
    have z := ((active (bound v) (le_refl i) (le_refl i) w).2 e)
    rw [List.length_cons,List.replicate_succ]
    exact congrArg₂ List.cons (by have := z.1;omega) (ih _ z.2.2)

theorem paired (i v) :
    ways i i i (2::2::v) = ways (i+1) (i+1) (i+1) (2::v)+2*ways (i+2) (i+2) (i+2) v := by
  rw [two (le_refl i) (le_refl i) (by omega : 2=i-i+(i-i)+2)]
  have h : i+1 < i+2 := by omega
  have f : branch i i i (2::v) 0 2=ways (i+2) (i+2) (i+2) v := by
    rw [branch,ite_eq_left (by unfold fits;omega),blocked_right h]
    simp [branch,fits]
  have g : branch i i i (2::v) 2 0=ways (i+2) (i+2) (i+2) v := by
    rw [branch,ite_eq_left (by unfold fits;omega),blocked_left h]
    simp [branch,fits]
  rw [f,g]
  omega

theorem const_two (i n) : ways i i i (List.replicate n 2)=jac n := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [ways,jac]
  | one =>
    rw [List.replicate_succ,two (le_refl i) (le_refl i) (by omega : 2=i-i+(i-i)+2)]
    simp [branch,ways,fits,jac]
  | more n f g =>
    rw [List.replicate_succ,List.replicate_succ,paired,← List.replicate_succ,g,f,step]

theorem sharp (v : List ℕ) :
    ways 0 0 0 v ≤ jac v.length ∧
    (ways 0 0 0 v=jac v.length ↔ v=List.replicate v.length 2) := by
  refine ⟨(bound v).le _ _ _,at_peak 0 v,fun e => ?_⟩
  exact (congrArg (ways 0 0 0) e).trans (const_two _ _)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
