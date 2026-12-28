module
public import WordBases.ShiftBands

/-! Forty-three verified ranges suffice above width 127. For each pair
the first number ends the range and the second bounds the middle index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


def bands128 : List (ℕ × ℕ) :=
  [(4,2),(7,4),(11,7),(15,10),(20,14),
    (26,19),(34,24),(47,31),(61,41),(69,47),
    (78,52),(94,60),(120,73),(127,96)]

theorem ok128 : blocks 128 11 127 3 bands128=true := by decide +kernel

def bands256 : List (ℕ × ℕ) :=
  [(4,2),(8,4),(15,8),(24,14),(36,23),
    (49,34),(71,47),(107,67),(144,95),(180,117),
    (242,149),(353,205),(559,306),(639,498)]

theorem ok256 : blocks 256 21 639 3 bands256=true := by decide +kernel

def bands1280 : List (ℕ × ℕ) :=
  [(4,2),(8,4),(16,8),(32,16),(64,32),
    (118,63),(189,116),(271,186),(357,267),(439,351),
    (513,430),(574,498),(618,547),(638,570),(639,573)]

theorem ok1280 : blocks 1280 640 639 3 bands1280=true := by decide +kernel

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
