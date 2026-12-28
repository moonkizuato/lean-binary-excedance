module
public import WordBases.OddSearch

/-! Integer checks of the surviving ordered height lists. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem checked_19_19_19 : certify [19,19,19] = true := by
  decide +kernel

theorem checked_19_19_23 : certify [19,19,23] = true := by
  decide +kernel

end FilterOdd

end WordBases.Window.Head
