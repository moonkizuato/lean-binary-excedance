import LeanExport.Basic

/-! Keep a long list of audited kernel names out of the OS command line. -/
open Lean LeanExport

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one file of theorem names")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `SequenceProofs},{module := `Sharp},{module := `WordBases}] {}
  let lines := (← IO.FS.lines file).toList
  if lines.isEmpty then throw (IO.userError "empty theorem list")
  let roots := lines.map fun name => (Syntax.decodeNameLit ("`" ++ name)).get!
  dumpEnv env (some roots) []
