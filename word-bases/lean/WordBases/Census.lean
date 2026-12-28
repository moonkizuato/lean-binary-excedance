module
public import WordBases.Residue

/-! The finite test. No compiler-evaluated proposition is imported as a theorem. -/
@[expose] public section
namespace WordBases
namespace Large

def flag (n : ℕ) : ℕ := if n = 0 then 0 else 1
def support (x : Triple) : Triple := (flag x.1,flag x.2.1,flag x.2.2)
def key (x : Triple) : ℕ := x.1+2*x.2.1+4*x.2.2

def initial : List Triple :=
  [0,1].flatMap fun i => [0,1].flatMap fun j => [0,1].map fun k => (i,j,k)

def s1 : List Signed :=
  [1,-1].flatMap fun s => initial.flatMap fun a => initial.flatMap fun b =>
    initial.flatMap fun c => initial.filterMap fun d =>
      if key a ≤ key b ∧ key b ≤ key c ∧ key c ≤ key d ∧ residueTest 2 s a b c d = true then
        some (s,a,b,c,d) else none

def s2 : List Signed := stage 1 1 3 2 2 24 [] s1
def s4 : List Signed := stage 3 2 4 2 1 240 [] s2
def s12 : List Signed := stage 4 4 4 3 0 65520 [] s4
def s36 : List Signed := stage 4 12 4 3 0 51319 [27] s12
def s144 : List Signed := stage 4 36 6 4 1 951473 [64] s36
def s288 : List Signed := stage 6 144 7 2 1 193 [128] s144
def s1440 : List Signed := stage 7 288 7 5 0 852841 [25,181,241] s288
def s4320 : List Signed := stage 7 1440 7 3 0 47197 [81,271,541,2161,8641,15121] s1440
def s8640 : List Signed := stage 7 4320 8 2 1 1153 [3457,256] s4320
def s25920 : List Signed := stage 8 8640 8 3 0 331777 [243,163,811,1297,1621,2593,3889,6481,10369] s8640
def s51840 : List Signed := stage 8 25920 9 2 1 641 [512,769] s25920

/-- The only finite computation in the uniform four-word upper bound. -/
def finiteCheck : Bool := s51840.all (fun r => (shortList ++ longList).contains r)

end Large
end WordBases
