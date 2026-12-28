module
public import WordBases.ShiftFortyThree

/-! A prime in a short interval below the row number restricts the
smallest folded position. The listed prime intervals cover all intermediate rows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


variable {p R B A : ℕ}

theorem below_prime (hp : p.Prime) (l : n<p) : ¬p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ,hp.dvd_mul]
    rintro (a|a)
    · exact l.not_ge (Nat.le_of_dvd (by omega) a)
    exact ih (by omega) a

theorem prime_factor (hp : p.Prime) (b : p≤n) (l : n-p<r) (u : r<p) :
    p ∣ n.choose r := by
  have d := Nat.dvd_factorial hp.pos b
  rw [← Nat.choose_mul_factorial_mul_factorial (show r≤n by omega),hp.dvd_mul,hp.dvd_mul] at d
  exact (d.resolve_right (below_prime hp (by omega))).resolve_right (below_prime hp u)

theorem Gate.near (g : Gate n r s t) (hp : p.Prime) (b : p≤n) (h : n<2*p) : r≤n-p := by
  have rs := g.rs
  have st := g.st
  have cap := g.cap
  by_contra! small
  have x := prime_factor hp b small (by omega)
  have y := prime_factor hp b (show n-p<s by omega) (by omega)
  have z := prime_factor hp b (show n-p<t by omega) (by omega)
  have q := Nat.dvd_gcd x (Nat.dvd_gcd y z)
  rw [g.prim.gcd_eq_one] at q
  exact hp.not_dvd_one q

def bridge (R B : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (B<a)
  | a, p::tail => decide (p.Prime ∧ p≤a ∧ R<p) && bridge R B (p+R+1) tail

theorem bridge_sound {xs : List ℕ} (h : bridge R B A xs=true) (g : Gate n r s t)
    (l : A≤n) (u : n≤B) : r≤R := by
  induction xs generalizing A with
  | nil => simp [bridge] at h;omega
  | cons p xs ih =>
    rw [bridge,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,ha,hr⟩,e⟩ := h
    by_cases d : n≤p+R
    · exact (g.near hp (by omega) (by omega)).trans (by omega)
    exact ih e (by omega)

def firstPrimes : List ℕ :=
  [127,139,151,163,173,181,193,199,211,223,233,241,251]

def nextPrimes : List ℕ :=
  [251,271,293,313,331,353,373,389,409,431,449,467,
   487,509,523,541,563,577,599,619,641,661,683,701,
   719,739,761,773,787,809,829,839,859,881,887,907,
   929,947,967,983,997,1019,1039,1061,1069,1091,1109,1129,
   1151,1171,1193,1213,1231,1249,1259]

theorem primes_first : bridge 11 255 128 firstPrimes=true := by decide +kernel

theorem primes_next : bridge 21 1279 256 nextPrimes=true := by decide +kernel

theorem Gate.reduce (g : Gate n r s t) (big : 128≤n) : t=2 := by
  have rs := g.rs
  have st := g.st
  have cap := g.cap
  have lt := g.test.bound
  by_contra ne
  by_cases first : n≤255
  · exact blocks_sound ok128 g.test big (bridge_sound primes_first g big first) (by omega) (by omega)
  by_cases second : n≤1279
  · exact blocks_sound ok256 g.test (by omega) (bridge_sound primes_next g (by omega) second)
      (by omega) (by omega)
  exact blocks_sound ok1280 g.test (by omega) (by omega) (by omega) (by omega)

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
