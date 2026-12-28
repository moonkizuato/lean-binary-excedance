module
public import WordBases.ShiftRatios

/-! Constraints on three distinct folded positions. The variable n is
the Pascal row, and the first two upper bounds use only coprimality. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


structure Gate (n r s t : ℕ) : Prop where
  rs : r<s
  st : s<t
  cap : 2*t≤n
  jump : n.choose t ≤ (n+2)*n.choose s
  link : Nat.gcd (n.choose s) (n.choose t) ≤ (n+2)*n.choose r
  prim : Nat.Coprime (n.choose r) (Nat.gcd (n.choose s) (n.choose t))

structure Test (n r s t : ℕ) : Prop where
  rs : r<s
  st : s<t
  cap : 2*t≤n
  jump : n.choose t ≤ (n+2)*n.choose s
  middle : n.choose s ≤ (n+2)*t.choose s*n.choose r
  lower : n.choose r ≤ t.choose s*s.choose r

theorem link_divides (h : s≤t) (b : t≤n) :
    n.choose s ∣ Nat.gcd (n.choose s) (n.choose t)*t.choose s := by
  have u : Nat.lcm (n.choose s) (n.choose t) ∣ n.choose t*t.choose s :=
    Nat.lcm_dvd (by rw [Nat.choose_mul h];exact dvd_mul_right _ _) (dvd_mul_right _ _)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.choose_pos b)
  rw [mul_left_comm (n.choose t)]
  refine dvd_trans ?_ (mul_dvd_mul_left _ u)
  rw [Nat.gcd_mul_lcm,mul_comm]

theorem Gate.test (g : Gate n r s t) : Test n r s t := by
  have rs := g.rs
  have st := g.st
  have cap := g.cap
  have d := link_divides st.le (show t≤n by omega)
  refine ⟨rs,st,cap,g.jump,?_,?_⟩
  · have f := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _
      (Nat.choose_pos (show s≤n by omega))) (Nat.choose_pos st.le)) d
    rw [mul_right_comm (n+2)]
    exact f.trans (Nat.mul_le_mul_right _ g.link)
  have a : n.choose r ∣ n.choose s*s.choose r := by
    rw [Nat.choose_mul rs.le];exact dvd_mul_right _ _
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos st.le) (Nat.choose_pos rs.le))
  apply g.prim.dvd_of_dvd_mul_left
  rw [← mul_assoc]
  exact a.trans (mul_dvd_mul_right d _)

theorem Test.down (g : Test n r s t) (h : 2*t≤m) (l : m≤n) : Test m r s t := by
  have rs := g.rs
  have st := g.st
  refine ⟨rs,st,h,?_,ratio_down rs (by omega) l g.middle,
    (Nat.choose_le_choose _ l).trans g.lower⟩
  simpa using ratio_down (a:=1) st (show t≤m by omega) l (by simpa using g.jump)

theorem Test.small (g : Test n r s t) (p : 0<r) : n≤s*t.choose s :=
  adjacent_bound p g.rs.le (by have := g.cap;have := g.st;omega) g.lower

theorem Test.product (g : Test n r s t) :
    n.choose t ≤ (n+2)^2*(t.choose s)^2*2^s := by
  calc
    _ ≤ (n+2)*((n+2)*t.choose s*n.choose r) :=
      g.jump.trans (Nat.mul_le_mul_left _ g.middle)
    _ ≤ (n+2)*((n+2)*t.choose s*(t.choose s*2^s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (g.lower.trans
        (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow s r))))
    _ = _ := by ring

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
