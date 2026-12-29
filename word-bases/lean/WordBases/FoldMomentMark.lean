module
public import WordBases.FoldMomentSplit

/-! Factorial moments divided by factorials. A marked position must carry a positive length on both strips. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def common : List ℕ → List ℕ → ℕ
  | x::u,y::t => if x=0 ∨ y=0 then common u t else common u t+1
  | _,_ => 0

def count (k i a b : ℕ) (v : List ℕ) :=
  ∑ z ∈ choices i a b v, (common z.1 z.2).choose k

variable {v : List ℕ}

theorem plain (i a b v) : count 0 i a b v=ways i a b v := by
  simp [count,card_choices]

theorem stop (k i a b) : count (k+1) i a b []=0 := by
  rw [count,choices]
  split <;> simp [common]

def arm (k i a b : ℕ) (v : List ℕ) (x y : ℕ) :=
  if fits i a x ∧ fits i b y then
    count (k+1) (i+1) (a+x) (b+y) v+
      if x=0 ∨ y=0 then 0 else count k (i+1) (a+x) (b+y) v
  else 0

theorem expand (k i a b w v) :
    count (k+1) i a b (w::v)=∑ x ∈ range (w+1),arm k i a b v x (w-x) := by
  rw [count,choices,sum_biUnion]
  · refine sum_congr rfl (fun x hx => ?_)
    rw [arm]
    split
    · rw [sum_image (put_inj _ _).injOn]
      split
      next h => simp [put,common,h,count]
      next h =>
        simp only [put,common,ite_eq_right h,Nat.choose_succ_succ,sum_add_distrib,count]
        exact Nat.add_comm _ _
    · simp
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro p hs ht
  dsimp only at hs ht
  split at hs
  · split at ht
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hs
      obtain ⟨s,_,e⟩ := mem_image.mp ht
      apply ne
      exact (List.cons.inj (congrArg Prod.fst e)).1.symm
    · simp at ht
  · simp at hs

theorem reject (z : ¬(fits i a x ∧ fits i b y)) : arm k i a b v x y=0 := by
  simp [arm,z]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
