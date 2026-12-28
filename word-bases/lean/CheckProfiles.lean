import WordBases.Products

/-! Cross-check the printed profile counts by direct enumeration.
This optional program is separate from the proofs. It accepts no witness list. -/

open WordBases.Multiplicity

private structure Totals where
  profiles : Nat := 0
  unique : Nat := 0
  six : Nat := 0
  products : Nat := 0
  extras : Nat := 0

private def record (m : Nat) (rev : List Nat) (s : Totals) : Totals :=
  let entries := rev.reverse.toArray
  let b : Fin m → Nat := fun i => entries[i.val]!
  let n := score b
  let atStart := n == 6 && factor b == 6
  { profiles := s.profiles+1
    unique := s.unique + (if n == 1 then 1 else 0)
    six := s.six + (if atStart then 1 else 0)
    products := s.products+n
    extras := s.extras + (if n == 6 && !atStart then 1 else 0) }

/-- At position i choose a weight between max i previous and m−1. -/
private def visit (m : Nat) : Nat → Nat → List Nat → Totals → Totals
  | 0, _, rev, s => record m rev s
  | n+1, previous, rev, s =>
    let lo := max (m-(n+1)) previous
    (List.range (m-lo)).foldl (fun r j =>
      visit m n (lo+j) ((lo+j)::rev) r) s

def main : IO Unit := do
  IO.println "arity,profiles,unique,exactly_six,at_least_seven,products,extras,examples"
  for i in List.range 12 do
    let m := i+1
    let s := visit m m 0 [] {}
    let seven := s.profiles-s.unique-s.six
    IO.println s!"{m},{s.profiles},{s.unique},{s.six},{seven},{s.products},{s.extras},{s.products+s.extras}"
    (← IO.getStdout).flush
