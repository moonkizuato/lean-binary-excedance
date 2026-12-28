module
public import WordBases.ShiftFence

/-! Certificates made of consecutive intervals. Their endpoints and both
numerical comparisons are checked in the kernel. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


variable {L U R A z B : ℕ}

def C (n k : ℕ) := if k≤n then n.factorial/(k.factorial*(n-k).factorial) else 0

theorem C_eq (n k : ℕ) : C n k=n.choose k := by
  unfold C
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def barrier (A R L U z : ℕ) : Bool :=
  let m := max A (2*L)
  let K := C U z
  let X := if (U-1)*K<m then 1 else
    min (K*2^(U-1)) (if R<z then C m R else K*2^(U-1))
  decide (0<z ∧ z≤L ∧ L≤U ∧ U≤2*z ∧ (m+2)*C m (z-1)<C m L ∧
    (m+2)*K*X<C m z)

theorem barrier_sound (ok : barrier A R L U z=true) (g : Test n r s t)
    (row : A≤n) (rr : r≤R) (lo : L≤t) (hi : t≤U) : False := by
  simp only [barrier,C_eq,decide_eq_true_eq] at ok
  obtain ⟨hz,hL,_,half,h1,h2⟩ := ok
  have cap := g.cap
  have hm : max A (2*L)≤n := by omega
  have low := left_fence g lo hm (by omega) hz hL h1
  exact h2.not_ge (fence g hi low half hm hz (by omega) rr)

def blocks (A R B : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | L, [] => decide (B<L)
  | L, (U,z)::xs => barrier A R L U z && blocks A R B (U+1) xs

theorem blocks_sound {xs : List (ℕ × ℕ)} (ok : blocks A R B L xs=true)
    (g : Test n r s t) (row : A≤n) (rr : r≤R) (lo : L≤t) (hi : t≤B) : False := by
  induction xs generalizing L with
  | nil => simp [blocks] at ok;omega
  | cons x xs ih =>
    obtain ⟨U,z⟩ := x
    rw [blocks,Bool.and_eq_true] at ok
    rcases le_or_gt t U with small|large
    · exact barrier_sound ok.1 g row rr lo small
    exact ih ok.2 large

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
