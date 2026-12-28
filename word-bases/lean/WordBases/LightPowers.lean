module
public import WordBases.ShiftThreshold

/-! Two integral power bounds for comparing neighboring stretches of a Pascal row. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

theorem lower_step (k m : ℕ) : (k+m)*k^m ≤ k*(k+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (k+(m+1))*k*k^m := by rw [pow_succ];ring
      _ ≤ (k+m)*(k+1)*k^m := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (k+m)*k^m*(k+1) := by ring
      _ ≤ k*(k+1)^m*(k+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem upper_step (h : m ≤ k+1) : (k+1-m)*(k+1)^m ≤ (k+1)*k^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : k+1-m=(k+1-(m+1))+1 := by omega
    calc
      _ = (k+1-(m+1))*(k+1)*(k+1)^m := by rw [pow_succ];ring
      _ ≤ (k+1-m)*k*(k+1)^m :=
        Nat.mul_le_mul_right _ (by rw [e];nlinarith [show k+1-(m+1)≤k by omega])
      _ = (k+1-m)*(k+1)^m*k := by ring
      _ ≤ (k+1)*k^m*k := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by rw [pow_succ,mul_assoc]

theorem gain (h : 0<k) : 2*k^k ≤ (k+1)^k := by
  apply Nat.le_of_mul_le_mul_left _ h
  exact le_trans (le_of_eq (show k*(2*k^k)=(k+k)*k^k by ring)) (lower_step k k)

theorem loss (a : ℕ) : (2*a+1)^a ≤ 2*(2*a)^a := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*a+1-a by omega)
  exact le_trans (upper_step (k:=2*a) (by omega))
    (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (by omega))

theorem weight (b) (h : u≤j) : b^u*j.choose u ≤ (b+1)^j := by
  rw [add_pow]
  have f := Finset.single_le_sum (f:=fun i => b^i*1^(j-i)*↑(j.choose i))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  simpa only [one_pow,mul_one,Nat.cast_id] using f

def bits (a : ℕ) := Nat.log 2 (2*a)+1

theorem near (ha : 0<a) (lo : u≤j) (hi : j≤n)
    (h : a*bits a*(j-u)≤n) : j.choose u^a ≤ 2^(2*n) := by
  have l := Nat.pow_le_pow_left (weight (2*a) lo) a
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm j a] at l
  have s := Nat.pow_le_pow_left (loss a) j
  rw [mul_pow,← pow_mul,← pow_mul] at s
  have z : (2*a)^(a*(j-u)) ≤ 2^n := by
    calc
      _ ≤ (2^bits a)^(a*(j-u)) := Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self (b:=2) (by decide) (2*a)).le _
      _ = 2^(a*bits a*(j-u)) := by rw [← pow_mul];congr 1;ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*a)^(u*a) by positivity)
  calc
    _ ≤ _ := l.trans s
    _ = (2*a)^(u*a) * (2^j * (2*a)^(a*(j-u))) := by
      rw [show a*j=u*a+a*(j-u) by
        nth_rw 1 [show j=u+(j-u) by omega]
        ring,pow_add]
      ring
    _ ≤ (2*a)^(u*a)*(2^n*2^n) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) z)
    _ = _ := by rw [← pow_add,← two_mul n]

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
