module
public import WordBases.ShiftTripleSmall

/-! The complete classification of interlacing unit sums with three
terms. Existence is checked separately from the implication. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


set_option maxHeartbeats 10000000 in
theorem small_checked : run 3 smallRow 13=true := by decide +kernel

theorem hit_iff : Hit n a u b v c w ↔ winner n a u b v c w := by
  constructor
  · intro h
    have chain := h.chain
    exact h.win (run_at small_checked (by omega) h.width_lt)
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by decide,by decide +kernel⟩

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
