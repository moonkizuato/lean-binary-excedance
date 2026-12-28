module
public import WordBases.BlockPolynomial

/-! A uniform restriction on the first zero of any row in a unit
block. Later bits of the word are unrestricted. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Finset Polynomial
variable {m n k r x : ℕ}

def modulus (r : ℕ) := (range r).lcm (fun t => t+1)

theorem modulus_dvd {d : ℕ} (lo : 1≤d) (hi : d≤r) : d ∣ modulus r := by
  have e := dvd_lcm (s:=range r) (f:=fun t => t+1) (b:=d-1) (mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem modulus_pos (r : ℕ) : 0<modulus r := by
  have a : modulus r ∣ r.factorial := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)
  exact Nat.pos_of_dvd_of_pos a (Nat.factorial_pos _)

private theorem choose_dvd {t : ℕ} (a : t<k+1) (b : k+1-t≤r) :
    k+1 ∣ modulus r * (k+1).choose t := by
  obtain ⟨c,e⟩ := modulus_dvd (show 1≤k+1-t by omega) b
  refine ⟨k.choose t*c,?_⟩
  rw [e]
  calc
    _ = (k+1).choose t * (k+1-t)*c := by ring
    _ = _ := by rw [← Nat.choose_mul_succ_eq];ring

/-- A word with first zero just after its k initial ones. -/
inductive First (k : ℕ) : ℕ → Prop
  | start (pos : 1≤k) : First k (2*(2^k-1))
  | zero {x : ℕ} (prev : First k x) : First k (2*x)
  | one {x : ℕ} (prev : First k x) : First k (2*x+1)

theorem first_coeff (a : First k x) (r q : ℕ) (b : wt x+1<q+r) :
    (↑(k+1):ℤ) ∣ (modulus r:ℤ) * (R x).coeff q := by
  induction a generalizing q with
  | start pos =>
    rw [wt_even,wt_mersenne] at b
    rw [R_even,R_ones,delta_monomial]
    cases q with
    | zero => simp
    | succ t =>
      rw [RowPoly.kernel]
      split
      · rename_i h
        exact_mod_cast choose_dvd h (show k+1-t≤r by omega)
      simp
  | zero prev ih =>
    rename_i y
    rw [wt_even] at b
    rw [R_even]
    have t := delta_sum (R y) (R_degree y) 0 q
    rw [pow_zero,one_mul] at t
    rw [t,mul_sum]
    apply Finset.dvd_sum
    intro i _
    rw [zero_add,← mul_assoc]
    by_cases p : i<q
    · rw [kernel_above p,mul_zero]; exact dvd_zero _
    exact dvd_mul_of_dvd_left (ih i (by omega)) _
  | one prev ih =>
    rw [wt_odd] at b
    cases q with
    | zero => rw [R_const,mul_zero];exact dvd_zero _
    | succ t =>
      rw [R_odd,coeff_X_mul]
      exact ih t (by omega)

theorem first_divisor (W : Fin n → ℕ) (h : ∀ i, wt (W i)<m+n)
    (unit : (Tiles.diagonal m W).det^2=1) (i : Fin n) (a : First k (W i))
    (depth : wt (W i)+1 ≤ m+r) : k+1 ∣ modulus r := by
  rw [← same_det m W h] at unit
  have p : (↑(k+1):ℤ) ∣ (modulus r:ℤ) * (ordinary m W).det := by
    rw [Matrix.det_eq_sum_mul_adjugate_row _ i,mul_sum]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (first_coeff a r (m+j.val+1) (by omega)) _
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at unit
  apply Int.natCast_dvd_natCast.mp
  rcases unit with u|u
  · rwa [u.1,mul_one] at p
  rwa [u.1,mul_neg_one,dvd_neg] at p

end WordBases.Pieces.WindowPoly
