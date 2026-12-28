module
public import WordBases.SpareMass

/-! Adjacent folded binomial coefficients have a large common factor.
A tunable power ratio will be used when there are at most four steps. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

def link (M u v : ℕ) := Nat.gcd (M.choose u) (M.choose v)

private theorem desc_ratio (uv : u≤v) (vm : v≤M) :
    M^u*v.descFactorial u ≤ v^u*M.descFactorial u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have step : M*(v-u) ≤ v*(M-u) := by
      have e : v-u+u=v := by omega
      have e' : M-u+u=M := by omega
      nlinarith [Nat.mul_le_mul_right u vm]
    rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    calc
      _ = (M^u*v.descFactorial u)*(M*(v-u)) := by ring
      _ ≤ (v^u*M.descFactorial u)*(v*(M-u)) := Nat.mul_le_mul (ih (by omega)) step
      _ = _ := by ring

theorem link_choose (uv : u≤v) (vm : v≤M) :
    M.choose u ≤ link M u v * v.choose u := by
  let L := Nat.lcm (M.choose u) (M.choose v)
  have d : L ∣ M.choose v * v.choose u :=
    Nat.lcm_dvd (by rw [Nat.choose_mul uv];exact dvd_mul_right _ _) (dvd_mul_right _ _)
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos vm) (Nat.choose_pos uv)) d
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos vm)
  calc
    _ = link M u v * L := (Nat.gcd_mul_lcm _ _).symm
    _ ≤ link M u v * (M.choose v * v.choose u) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

theorem link_ratio (uv : u≤v) (vm : v≤M) :
    M^u ≤ link M u v * v^u := by
  have e := desc_ratio uv vm
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      ← mul_assoc,← mul_assoc,mul_right_comm (M^u),mul_right_comm (v^u)] at e
  have h := Nat.le_of_mul_le_mul_right e (Nat.factorial_pos u)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos uv)
  exact h.trans ((Nat.mul_le_mul_left _ (link_choose uv vm)).trans (le_of_eq (by ring)))

theorem link_trade (up : 0<u) (uv : u≤v) (vm : 2*v≤M) (au : a≤u) :
    M^a*2^(u-a) ≤ link M u v * v^a := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<v^(u-a) from pow_pos (by omega) _)
  calc
    _ = M^a*(2*v)^(u-a) := by rw [mul_pow,mul_assoc]
    _ ≤ M^a*M^(u-a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vm _)
    _ = M^u := by rw [← pow_add,Nat.add_sub_of_le au]
    _ ≤ _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le au];exact link_ratio uv (by omega)

theorem link_pow (up : 0<u) (uv : u≤v) (vm : 2*v≤M) : 2^u ≤ link M u v := by
  simpa using link_trade up uv vm (Nat.zero_le _)

end WordBases.Pieces.WindowPoly.Spare
