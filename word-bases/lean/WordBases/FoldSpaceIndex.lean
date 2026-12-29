module
public import WordBases.FoldSpacePaths

/-! Changing from a split index to endpoint pairs with the prescribed prefix sum. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] {x y w : ℕ}

theorem move_entry (z : K) (i a b : ℕ) (h : 0<x+y) :
    move z i (a,b) (a+x,b+y)=exitWeight z i a b x y := by
  simp only [move,exitWeight,ready,past,edge,fits,inc]
  split_ifs <;> first | omega | simp

theorem move_vanish (z : K) (i : ℕ) (p q : State)
    (h : q.1<p.1 ∨ q.2<p.2) : move z i p q=0 := by
  simp only [move,ready,past,edge]
  split_ifs <;> first | omega | simp

theorem flow_transfer (z : K) (i a b : ℕ) (v : List ℕ) (hw : 0<w) :
    flow z i a b (w::v)=∑ q ∈ antidiagonal (a+b+w),
      move z i (a,b) q * flow z (i+1) q.1 q.2 v := by
  let jump : ℕ → State := fun x => (a+x,b+(w-x))
  let g : State → K := fun q => move z i (a,b) q * flow z (i+1) q.1 q.2 v
  have inj : Function.Injective jump := by
    intro x y e
    have u := congrArg Prod.fst e
    dsimp [jump] at u
    omega
  calc
    _ = ∑ q ∈ (range (w+1)).image jump, g q := by
      rw [sum_image inj.injOn,flow_cons]
      refine sum_congr rfl (fun x hx => ?_)
      have := mem_range.mp hx
      dsimp [jump,g]
      rw [move_entry _ _ _ _ (by omega)]
    _ = _ := by
      apply sum_subset
      · intro q hq
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
        have := mem_range.mp hx
        rw [mem_antidiagonal]
        dsimp [jump]
        omega
      · intro q hq ne
        rw [mem_antidiagonal] at hq
        have bad : q.1<a ∨ q.2<b := by
          by_contra e
          apply ne
          refine mem_image.mpr ⟨q.1-a,mem_range.mpr (by omega),?_⟩
          exact Prod.ext (by dsimp [jump];omega) (by dsimp [jump];omega)
        dsimp only [g]
        rw [move_vanish z i (a,b) q bad,zero_mul]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
