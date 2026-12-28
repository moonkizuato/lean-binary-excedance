import WordBases.Census
open WordBases Large

/-- Run the exact finite Boolean test appearing in the conditional Lean theorem.
This program prints the tested residues as an extra independent cross-check. -/
def main : IO Unit := do
  IO.println "Starting uniform weight-three census"
  (← IO.getStdout).flush
  IO.println s!"period 1, count {s1.length}"
  (← IO.getStdout).flush
  IO.println s!"period 2, count {s2.length}"
  (← IO.getStdout).flush
  IO.println s!"period 4, count {s4.length}"
  (← IO.getStdout).flush
  IO.println s!"period 12, count {s12.length}"
  (← IO.getStdout).flush
  IO.println s!"period 36, count {s36.length}"
  (← IO.getStdout).flush
  IO.println s!"period 144, count {s144.length}"
  (← IO.getStdout).flush
  IO.println s!"period 288, count {s288.length}"
  (← IO.getStdout).flush
  IO.println s!"period 1440, count {s1440.length}"
  (← IO.getStdout).flush
  IO.println s!"period 4320, count {s4320.length}"
  (← IO.getStdout).flush
  IO.println s!"period 8640, count {s8640.length}"
  (← IO.getStdout).flush
  IO.println s!"period 25920, count {s25920.length}"
  (← IO.getStdout).flush
  IO.println s!"period 51840, count {s51840.length}"
  (← IO.getStdout).flush
  for r in s51840 do
    IO.println s!"signed {r}"
  if !finiteCheck then throw (IO.userError "uncovered class")
  if s51840.length != 37 then throw (IO.userError "unexpected census size")
  IO.println "finiteCheck = true"
