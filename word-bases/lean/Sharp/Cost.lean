module

public import Sharp.Envelope
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Accounting for the location of the last pivot. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror

def B (r i : ℕ) := scale i * S r i ^ 2
def tail (r j : ℕ) := ∑ i ∈ Ico j (r+1), B r i
def H (r j : ℕ) := scale j * tail r (j+1)
def D (k : ℕ) := ∏ i ∈ range k, scale i
def minimum (k r : ℕ) := D (k-1) * tail r (k-1)

theorem D_pos (k : ℕ) : 0 < D k := prod_pos fun i _ => scale_pos i

theorem D_succ (k : ℕ) : D (k+1) = D k * scale k := prod_range_succ _ _

theorem B_pos {i r : ℕ} (hi : i ≤ r) : 0 < B r i :=
  Nat.mul_pos (scale_pos i) (pow_pos (S_pos hi) _)

theorem tail_step {r i : ℕ} (hi : i ≤ r) :
    tail r i = B r i + tail r (i+1) :=
  sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hi) _

theorem tail_pos {i r : ℕ} (hi : i ≤ r) : 0 < tail r i := by
  rw [tail_step hi]
  exact Nat.add_pos_left (B_pos hi) _

private theorem cost_aux {j r p : ℕ} (hj : j < r)
    (hp : p+2*j ≤ 2*r)
    (h : (j+1)*(j+2)+p^2 < p^2*(j*(j+1))) :
    B r j + B r (j+1) < (j*(j+1)) * B r (j+1) := by
  have h0 : p*S r j ≤ (j+1)*(j+2)*S r (j+1) := by
    have aux := Nat.le_trans (Nat.mul_le_mul_right (S r j) hp) (splitting r j)
    rw [Nat.add_mul, Nat.add_comm (p*S r j)] at aux
    exact Nat.le_of_add_le_add_left aux
  have h1 : p^2 * B r j ≤ (j+1)*(j+2)*B r (j+1) := by
    unfold B
    rw [scale_step]
    calc
      _ = scale j * (p*S r j)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left (scale j) (Nat.pow_le_pow_left h0 2)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := p^2)
  rw [Nat.mul_add, ← Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.add_le_add_right h1 _)
  rw [← Nat.add_mul]
  exact Nat.mul_lt_mul_of_pos_right h (B_pos hj)

theorem cost_step {i r : ℕ} (hi : i+1 < r) (hr : 3 ≤ r) :
    H r i < H r (i+1) := by
  have h : B r (i+1) + B r (i+2) < (i+1)*(i+2)*B r (i+2) := by
    cases i with
    | zero => exact cost_aux (p:=4) hi (by omega) (by decide)
    | succ t =>
      apply cost_aux (p:=2) hi (by omega)
      calc
        _ < (t+1+1+1)*(t+1+1+2)+2^2+(3*t^2+13*t+8) :=
          Nat.lt_add_of_pos_right (by omega)
        _ = _ := by ring
  have hx : B r (i+1) + tail r (i+2) < (i+1)*(i+2)*tail r (i+2) := by
    rw [tail_step (show i+2 ≤ r from hi), ← Nat.add_assoc, Nat.mul_add]
    exact Nat.add_lt_add_of_lt_of_le h
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  unfold H
  rw [scale_step, tail_step hi.le, mul_comm ((i+1)*(i+2)), Nat.mul_assoc (scale i)]
  exact Nat.mul_lt_mul_of_pos_left hx (scale_pos _)

theorem cost_lt {i j r : ℕ} (h : i < j) (hj : j < r) (hr : 3 ≤ r) :
    H r i < H r j := by
  induction j, h using Nat.le_induction with
  | base => exact cost_step hj hr
  | succ j _ ih => exact (ih (by omega)).trans (cost_step hj hr)

theorem minimum_pos {k r : ℕ} (h : k-1 ≤ r) : 0 < minimum k r :=
  Nat.mul_pos (D_pos _) (tail_pos h)

theorem minimum_eq (k r : ℕ) :
    minimum (k+2) r = D k * H r k := by
  unfold minimum H
  rw [show k+2-1=k+1 by omega, D_succ, mul_assoc]

end Sharp
