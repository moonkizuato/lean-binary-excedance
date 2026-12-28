module
public import WordBases.Boundary

/-! Small calculus for the integer formulation of normalized limits. -/
@[expose] public section
namespace WordBases.Pieces
variable {a b : ℕ → ℕ} {A B : ℕ}

theorem AtRate.eventually_eq (f : AtRate a A) (N : ℕ) (e : ∀ n≥N, b n=a n) :
    AtRate b A := by
  intro k
  obtain ⟨M,h⟩ := f k
  refine ⟨M+N,fun n hn => ?_⟩
  rw [e _ (by omega)]
  exact h _ (by omega)

theorem AtRate.mul (f : AtRate a A) (r : ℕ) : AtRate (fun n => r*a n) (r*A) := by
  intro k
  obtain ⟨N,h⟩ := f (k*r)
  refine ⟨N,fun n hn => ?_⟩
  have e := h n hn
  dsimp only
  push_cast at e ⊢
  rw [show (180:ℤ)*(r*a n:ℤ)-(r*A:ℤ)*3^n=r*(180*(a n:ℤ)-(A:ℤ)*3^n) by ring,
    abs_mul,abs_of_nonneg (Int.natCast_nonneg r),← mul_assoc]
  exact e

theorem AtRate.plus (f : AtRate a A) (g : AtRate b B) :
    AtRate (fun n => a n+b n) (A+B) := by
  intro k
  obtain ⟨M,h⟩ := f (2*k)
  obtain ⟨N,t⟩ := g (2*k)
  refine ⟨M+N,fun n hn => ?_⟩
  have x := h n (by omega)
  have y := t n (by omega)
  dsimp only
  push_cast at x y ⊢
  let r := (180:ℤ)*a n-A*3^n
  let s := (180:ℤ)*b n-B*3^n
  rw [show (180:ℤ)*(a n+b n:ℤ)-(A+B:ℤ)*3^n=r+s by unfold r s;ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le r s) (Int.natCast_nonneg k)).trans ?_
  unfold r s
  linarith

theorem AtRate.shift (f : AtRate a A) : AtRate (fun n => a (n+1)) (3*A) := by
  intro k
  obtain ⟨N,h⟩ := f (3*k)
  refine ⟨N,fun n hn => ?_⟩
  have e := h (n+1) (by omega)
  dsimp only
  push_cast at e ⊢
  rw [pow_succ,show (A:ℤ)*(3^n*3)=3*A*3^n by ring] at e
  linarith

theorem boundary_rate (f : AtRate a A) (i : ℕ) :
    AtRate (fun n => boundary i (a n) (a (n+1)) (a (n+2)))
      (boundary i 1 3 9*A) := by
  have h := f.shift
  have g := h.shift
  match i with
  | 0 => simpa only [boundary,one_mul] using f
  | 1 => exact h
  | 2 => rw [show boundary 2 1 3 9*A=3*(3*A) by norm_num [boundary]; omega]; exact g
  | 3 =>
    rw [show boundary 3 1 3 9*A=(14*A+3*A)+3*(3*A) by norm_num [boundary]; omega]
    exact ((f.mul 14).plus h).plus g
  | 4 =>
    rw [show boundary 4 1 3 9*A=(14*A+15*(3*A))+2*(3*(3*A)) by norm_num [boundary]; omega]
    exact ((f.mul 14).plus (h.mul 15)).plus (g.mul 2)
  | 5 =>
    rw [show boundary 5 1 3 9*A=(28*A+16*(3*A))+16*(3*(3*A)) by norm_num [boundary]; omega]
    exact ((f.mul 28).plus (h.mul 16)).plus (g.mul 16)
  | 6 =>
    rw [show boundary 6 1 3 9*A=(196*A+42*(3*A))+29*(3*(3*A)) by norm_num [boundary]; omega]
    exact ((f.mul 196).plus (h.mul 42)).plus (g.mul 29)
  | k+7 =>
    rw [show boundary (k+7) 1 3 9*A=(308*A+148*(3*A))+57*(3*(3*A)) by
      norm_num [boundary]; omega]
    exact ((f.mul 308).plus (h.mul 148)).plus (g.mul 57)

end WordBases.Pieces
