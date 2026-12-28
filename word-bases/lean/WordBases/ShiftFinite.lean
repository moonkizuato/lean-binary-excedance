module
public import WordBases.ShiftPrime

/-! A descending integer sieve for small rows. If an upper bound fails,
all smaller positions at that depth can be skipped by monotonicity. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


def run (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f (lo+m) && run lo f m

theorem run_at {f : ℕ → Bool} (h : run a f b=true) (l : a≤c) (u : c<a+b) :
    f c=true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [run,Bool.and_eq_true] at h
    rcases (show c≤a+b by omega).eq_or_lt with e|lt
    · rw [e];exact h.1
    exact ih h.2 lt

def inner (n D : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide ((n+2)*C n k<D) ||
    (decide (1<Nat.gcd (C n k) D) && inner n D k)

def middle (n t : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide ((n+2)*C n k<C n t) ||
    (inner n (Nat.gcd (C n k) (C n t)) k && middle n t k)

def clear (n : ℕ) := run 3 (fun t => middle n t t) (n/2-2)

theorem Gate.inner_false (g : Gate n r s t) (l : r<a) (u : a≤s) :
    inner n (Nat.gcd (C n s) (C n t)) a≠true := by
  have st := g.st
  have cap := g.cap
  induction a with
  | zero => omega
  | succ a ih =>
    rw [ne_eq,inner,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq]
    rintro (e|⟨e,b⟩)
    · simp only [C_eq] at e
      exact e.not_ge (g.link.trans (Nat.mul_le_mul_left _ (mono_choose (by omega) (by omega))))
    by_cases f : r=a
    · simp only [C_eq,← f,g.prim.gcd_eq_one] at e
      omega
    exact ih (by omega) (by omega) b

theorem Gate.middle_false (g : Gate n r s t) (l : s<a) (u : a≤t) :
    middle n t a≠true := by
  have cap := g.cap
  induction a with
  | zero => omega
  | succ a ih =>
    rw [ne_eq,middle,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true]
    rintro (e|⟨e,b⟩)
    · simp only [C_eq] at e
      exact e.not_ge (g.jump.trans (Nat.mul_le_mul_left _ (mono_choose (by omega) (by omega))))
    by_cases f : s=a
    · subst a
      exact g.inner_false g.rs le_rfl e
    exact ih (by omega) (by omega) b

theorem Gate.stop (g : Gate n r s t) (h : clear n=true) : t=2 := by
  have cap := g.cap
  have rs := g.rs
  have st := g.st
  by_contra ne
  exact g.middle_false g.st le_rfl (run_at (a:=3) (b:=n/2-2) (f:=fun x => middle n x x) h (c:=t) (by omega) (by omega))

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
