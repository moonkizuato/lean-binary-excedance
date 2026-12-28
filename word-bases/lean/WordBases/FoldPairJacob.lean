module
public import WordBases.GoldenLimit

/-! Jacobsthal numbers shifted by one. They are the exact largest fiber sizes for the sum of two strip digits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def jac : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => jac (n+1)+2*jac n

theorem step (n) : jac (n+2)=jac (n+1)+2*jac n := by rw [jac]

theorem jac_pos (n) : 0<jac n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n f g => rw [step];omega

theorem jac_le (n) : jac n≤jac (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [step];omega

theorem jac_lt (h : 0<n) : jac n<jac (n+1) := by
  cases n with
  | zero => omega
  | succ n => rw [step];have := jac_pos n;omega

theorem jac_mono : Monotone jac := monotone_nat_of_le_succ jac_le

theorem add_jac (n) : jac (n+1)+jac n=2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [step,pow_succ,← ih];omega

theorem jac_closed (n) : 3*jac n + n%2 = 2^(n+1) + (1-n%2) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];have := add_jac n;omega

theorem jac_twice (n) : jac (n+1)+ (1-n%2) = 2*jac n + n%2 := by
  have := add_jac n
  have := jac_closed n
  omega

theorem jac_pow (n) : jac n≤2^n := by
  cases n with
  | zero => decide
  | succ n => rw [← add_jac];omega

def cap (n r : ℕ) := if r≤n then jac (n-r) else 0

theorem cap_mono (h : r≤s) : cap n s≤cap n r := by
  unfold cap
  split_ifs <;> first | exact jac_mono (by omega) | omega

theorem cap_le (n r) : cap n r≤jac n := by
  unfold cap
  split_ifs
  · exact jac_mono (by omega)
  · omega

theorem cap_pos (h : r≤n) : 0<cap n r := by
  rw [cap,ite_eq_left h];exact jac_pos _

theorem cap_zero (n) : cap n 0=jac n := by simp [cap]

theorem cap_step (n r) : cap (n+1) (r+1)=cap n r := by simp [cap]

theorem cap_drop (h : 2≤r) (e : r≤n) : 2*cap n r < jac n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
  rw [add_comm 2,step]
  have z := cap_mono (n:=m+2) h
  rw [cap_step,cap_step,cap_zero] at z
  have := jac_pos (m+1)
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
