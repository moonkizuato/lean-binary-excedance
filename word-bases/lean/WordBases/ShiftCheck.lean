module
public import WordBases.ShiftFinite

/-! Exact small-row certificate. All comparisons reduce by the kernel. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


set_option maxHeartbeats 8000000 in
theorem verified : run 16 clear 112=true := by decide +kernel

theorem Gate.reduced (g : Gate n r s t) (big : 16≤n) : r=0 ∧ s=1 ∧ t=2 := by
  have x : t=2 := by
    by_cases b : n<128
    · exact g.stop (run_at verified big b)
    exact g.reduce (by omega)
  have rs := g.rs
  have st := g.st
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
