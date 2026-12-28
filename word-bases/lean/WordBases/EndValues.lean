module
public import WordBases.LightValues

/-! The scalar table at both ends. Twice the response keeps every
coefficient integral. Here the length of the original block is n+6. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly

def AllowedNode (w : ℕ) : Prop := w=1 ∨ w=2 ∨ w=3 ∨ w=6

def lineValue (w : ℕ) (x y z : ℤ) : ℤ :=
  (w:ℤ)*x - (w.choose 2:ℤ)*y + (w.choose 3:ℤ)*z

@[simp] theorem line1 (x y z : ℤ) : lineValue 1 x y z=x := by
  norm_num [lineValue,Nat.choose]

@[simp] theorem line2 (x y z : ℤ) : lineValue 2 x y z=2*x-y := by
  norm_num [lineValue,Nat.choose]

@[simp] theorem line3 (x y z : ℤ) : lineValue 3 x y z=3*x-3*y+z := by
  norm_num [lineValue,Nat.choose]

@[simp] theorem line6 (x y z : ℤ) : lineValue 6 x y z=6*x-15*y+20*z := by
  norm_num [lineValue,Nat.choose]

def twiceValue (n w a : ℕ) := 2*entry (n+3) w a

private theorem twice_as_line (n w a : ℕ) :
    twiceValue n w a = lineValue w (2*((n+4).choose a:ℤ)) (2*((n+5).choose a:ℤ))
      (2*((n+6).choose a:ℤ)) := by
  unfold twiceValue entry lineValue
  ring

private theorem scaled_choose2 (n : ℕ) :
    2*((n+1).choose 2:ℤ)=((n:ℤ)+1)*n := by
  have g := congrArg (fun x : ℕ => (x:ℤ)) (twice_two (n+1))
  rw [Nat.add_sub_cancel] at g
  push_cast at g
  rw [mul_comm]
  exact g

theorem val1 (n w : ℕ) :
    twiceValue n w 1 = lineValue w (2*((n:ℤ)+4)) (2*((n:ℤ)+5)) (2*((n:ℤ)+6)) := by
  rw [twice_as_line]
  simp [Nat.choose_one_right]

theorem val2 (n w : ℕ) :
    twiceValue n w 2 = lineValue w (((n:ℤ)+4)*(n+3)) (((n:ℤ)+5)*(n+4))
      (((n:ℤ)+6)*(n+5)) := by
  rw [twice_as_line,scaled_choose2 (n+3),scaled_choose2 (n+4),scaled_choose2 (n+5)]
  push_cast
  congr 1

theorem valBack3 (n w : ℕ) :
    twiceValue n w (n+3) = lineValue w (2*((n:ℤ)+4)) (((n:ℤ)+5)*(n+4))
      (2*((n+6).choose 3:ℤ)) := by
  rw [twice_as_line,Nat.choose_symm_of_eq_add (show n+4=n+3+1 from rfl),
    Nat.choose_symm_of_eq_add (show n+5=n+3+2 from rfl),
    Nat.choose_symm_of_eq_add (show n+6=n+3+3 from rfl),Nat.choose_one_right,
    scaled_choose2 (n+4)]
  push_cast
  congr 1

theorem valBack2 (n w : ℕ) :
    twiceValue n w (n+4) = lineValue w 2 (2*((n:ℤ)+5)) (((n:ℤ)+6)*(n+5)) := by
  rw [twice_as_line,Nat.choose_self,Nat.choose_symm_of_eq_add (show n+5=n+4+1 from rfl),
    Nat.choose_symm_of_eq_add (show n+6=n+4+2 from rfl),Nat.choose_one_right,
    scaled_choose2 (n+5)]
  push_cast
  congr 1

theorem valBack1 (n w : ℕ) :
    twiceValue n w (n+5) = lineValue w 0 2 (2*((n:ℤ)+6)) := by
  rw [twice_as_line,Nat.choose_eq_zero_of_lt (show n+4<n+5 by omega),Nat.choose_self,
    Nat.choose_symm_of_eq_add (show n+6=n+5+1 from rfl),Nat.choose_one_right]
  push_cast
  congr 1

theorem valBack0 (n w : ℕ) :
    twiceValue n w (n+6) = lineValue w 0 0 2 := by
  rw [twice_as_line,Nat.choose_eq_zero_of_lt (show n+4<n+6 by omega),
    Nat.choose_eq_zero_of_lt (show n+5<n+6 by omega),Nat.choose_self]
  norm_num

end WordBases.Pieces.WindowPoly
