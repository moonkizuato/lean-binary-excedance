module
public import WordBases.ShiftTripleBound

/-! The remaining search follows the six interlacing inequalities. It
checks the signed integer sum, without computing any determinant. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


def winner (n a u b v c w : ℕ) : Prop :=
  n=6 ∧ a=2 ∧ u=3 ∧ b=3 ∧ v=5 ∧ c=5 ∧ w=6

def fast (n a u : ℕ) := (u:ℤ)*((-1:ℤ)^a*(C n a:ℤ))

def trial (n a u b v c w : ℕ) : Bool :=
  decide ((fast n a u+fast n b (v-u)+fast n c (w-v)).natAbs≠1 ∨
    (n=6 ∧ a=2 ∧ u=3 ∧ b=3 ∧ v=5 ∧ c=5 ∧ w=6))

def smallRow (n : ℕ) :=
  run 1 (fun a =>
  run (a+1) (fun u =>
  run u (fun b =>
  run (b+1) (fun v =>
  run v (fun c =>
  run (c+1) (trial n a u b v c) (n+1-c))
    (n+1-v)) (n-b)) (n-u)) (n-1-a)) (n-2)

theorem Hit.win (h : Hit n a u b v c w) (check : smallRow n=true) : winner n a u b v c w := by
  obtain ⟨⟨p,l,i,j,k,z,r⟩,d⟩ := h
  unfold smallRow at check
  have x := run_at check p (c:=a) (by omega)
  have y := run_at x (c:=u) (by omega) (by omega)
  have e := run_at y (c:=b) (by omega) (by omega)
  have f := run_at e (c:=v) (by omega) (by omega)
  have g := run_at f (c:=c) (by omega) (by omega)
  have z0 := run_at g (c:=w) (by omega) (by omega)
  simp only [trial,decide_eq_true_eq,fast,C_eq] at z0
  exact z0.resolve_left (fun ne => ne d)

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
