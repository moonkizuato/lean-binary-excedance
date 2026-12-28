import WordBases.Mixed
open WordBases.Window

def main : IO Unit := do
  IO.println "stage,period,cutoff,modulus,equal,mixed"
  IO.println s!"1,1,1,2,{table1.length},{mix1.length}"
  (← IO.getStdout).flush
  IO.println s!"2,2,1,6,{table2.length},{mix2.length}"
  (← IO.getStdout).flush
  IO.println s!"3,4,1,30,{table3.length},{mix3.length}"
  (← IO.getStdout).flush
  IO.println s!"4,4,4,48,{table4.length},{mix4.length}"
  (← IO.getStdout).flush
  IO.println s!"5,12,4,819,{table5.length},{mix5.length}"
  (← IO.getStdout).flush
  IO.println s!"6,36,4,18981,{table6.length},{mix6.length}"
  (← IO.getStdout).flush
  IO.println s!"7,72,5,2336,{table7.length},{mix7.length}"
  (← IO.getStdout).flush
  IO.println s!"8,144,6,1088,{table8.length},{mix8.length}"
  (← IO.getStdout).flush
  IO.println s!"9,432,6,3822957,{table9.length},{mix9.length}"
  (← IO.getStdout).flush
  IO.println s!"10,864,7,12416,{table10.length},{mix10.length}"
  (← IO.getStdout).flush
  IO.println s!"11,1728,8,28508416,{table11.length},{mix11.length}"
  (← IO.getStdout).flush
  IO.println s!"12,5184,8,133209859689,{table12.length},{mix12.length}"
  (← IO.getStdout).flush
  IO.println s!"cleared = {cleared}"
  IO.println s!"checkedMix = {checkedMix}"
