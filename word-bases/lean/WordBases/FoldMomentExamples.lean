module
public import WordBases.FoldMomentHeight

/-! Exact witnesses for the range of the weight theorem and the exception in the common-cut problem. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

theorem ties :
    marked 1 [2,2]=2 ∧ marked 1 [1,3]=2 ∧ marked 1 [3,1]=2 := by
  decide +kernel

theorem tilt_below :
    mass 4 5 [2,2,2]=29696 ∧ mass 4 5 [3,0,3]=32800 ∧
    mass 4 5 [2,2,2]<mass 4 5 [3,0,3] := by
  decide +kernel

theorem third_order (a b : ℕ) :
    mass a b [2,2,2] = a^6+4*a^4*b^2 ∧
    mass a b [3,0,3] = 2*a^2*b^4+2*a^4*b^2 := by
  have p : fiber [2,2,2] = {
    ([(0,0,1),(1,1,2),(2,2,3)],[(0,0,1),(1,1,2),(2,2,3)]),
    ([(0,0,2),(2,2,3)],[(0,1,2),(2,2,3)]),
    ([(0,1,2),(2,2,3)],[(0,0,2),(2,2,3)]),
    ([(0,0,1),(1,1,3)],[(0,0,1),(1,2,3)]),
    ([(0,0,1),(1,2,3)],[(0,0,1),(1,1,3)])} := by decide +kernel
  have q : fiber [3,0,3] = {
    ([(0,0,3)],[(0,2,3)]),
    ([(0,2,3)],[(0,0,3)]),
    ([(0,0,1),(1,2,3)],[(0,0,2),(2,2,3)]),
    ([(0,0,2),(2,2,3)],[(0,0,1),(1,2,3)])} := by decide +kernel
  constructor <;> simp [mass,p,q,weight] <;> ring

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
