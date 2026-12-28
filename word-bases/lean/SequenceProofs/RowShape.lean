module

public import SequenceProofs.AdjointRows

/-!
# A stronger row inequality for the A379817 triangle

For v(j)=j! T(n,j), put g(j)=(j+1)v(j). The next odd row consists
of adjacent sums of g (with a zero on the left), and the next even
row is the same list without its first entry. This gives strict
log-concavity of the factorial-weighted rows using only natural numbers.
-/

@[expose] public section

namespace SequenceProofs
namespace RowShape

open Tags

def Shape (v : ℕ → ℕ) : Prop :=
  (∀ i, v i = 0 → v (i+1) = 0) ∧
  (∀ i, 0 < v (i+1) → v i * v (i+2) < v (i+1)^2)

def raise (v : ℕ → ℕ) (i : ℕ) : ℕ := (i+1)*v i

def adjacent (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | i+1 => v i + v (i+1)

def scaled (n j : ℕ) : ℕ := j.factorial * row n j

theorem weak {v : ℕ → ℕ} (h : Shape v) (i : ℕ) :
    v i * v (i+2) ≤ v (i+1)^2 := by
  by_cases hz : v (i+1) = 0
  · rw [h.1 _ hz, mul_zero]
    exact Nat.zero_le _
  · exact (h.2 i (Nat.pos_of_ne_zero hz)).le

private theorem raised {v : ℕ → ℕ} (h : Shape v) : Shape (raise v) := by
  constructor
  · intro i hi
    rw [raise, Nat.mul_eq_zero] at hi
    rw [raise, h.1 i (hi.resolve_left (Nat.succ_ne_zero _)), mul_zero]
  · intro i hi
    have hp : 0 < v (i+1) := Nat.pos_of_ne_zero fun he => by
      rw [raise, he, mul_zero] at hi
      omega
    calc
      raise v i * raise v (i+2) = (i+1)*(i+3)*(v i*v (i+2)) := by unfold raise; ring
      _ ≤ (i+1)*(i+3)*v (i+1)^2 := Nat.mul_le_mul_left _ (weak h i)
      _ < ((i+1)*(i+3)+1)*v (i+1)^2 :=
        (Nat.mul_lt_mul_right (pow_pos hp 2)).mpr (Nat.lt_succ_self _)
      _ = _ := by unfold raise; ring

private theorem shifted_window {a b c d : ℕ}
    (h0 : a*c ≤ b^2) (h1 : b*d ≤ c^2)
    (h0' : 0 < b → a*c < b^2) (h1' : 0 < c → b*d < c^2)
    (hp : 0 < b+c) : (a+b)*(c+d) < (b+c)^2 := by
  have he : a*d ≤ b*c := by
    by_cases hz : c = 0
    · subst c
      have hd : d = 0 := by
        by_contra hd
        have := Nat.mul_pos (show 0 < b by omega) (Nat.pos_of_ne_zero hd)
        simpa using this.trans_le h1
      simp [hd]
    · apply (Nat.mul_le_mul_right_iff (Nat.pos_of_ne_zero hz)).mp
      calc
        a*d*c = a*c*d := by ring
        _ ≤ b^2*d := Nat.mul_le_mul_right _ h0
        _ = b*(b*d) := by ring
        _ ≤ b*c^2 := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
  have hs : a*c+b*d < b^2+c^2 := by
    rcases Nat.eq_zero_or_pos b with hb|hb
    · exact add_lt_add_of_le_of_lt h0 (h1' (by omega))
    · exact add_lt_add_of_lt_of_le (h0' hb) h1
  calc
    _ = (a*c+b*d)+(a*d+b*c) := by ring
    _ < (b^2+c^2)+(b*c+b*c) := add_lt_add_of_lt_of_le hs (Nat.add_le_add_right he _)
    _ = _ := by ring

private theorem adjacent_shape {v : ℕ → ℕ} (h : Shape v) : Shape (adjacent v) := by
  constructor
  · intro i hi
    cases i with
    | zero =>
      rw [adjacent] at hi
      rw [adjacent, h.1 _ hi, hi, zero_add]
    | succ i =>
      rw [adjacent] at hi
      have he : v (i+1) = 0 := by omega
      rw [adjacent, h.1 _ he, he, zero_add]
  · intro i hi
    cases i with
    | zero =>
      simpa only [adjacent, zero_add] using
        (shifted_window (a:=0) (b:=v 0) (c:=v 1) (d:=v 2)
          (by simp) (weak h 0) (fun hp => by rw [zero_mul]; exact pow_pos hp _) (h.2 0) hi)
    | succ i =>
      exact shifted_window (weak h i) (weak h (i+1)) (h.2 i) (h.2 (i+1)) hi

private theorem scaled_odd (n : ℕ) : scaled (2*n+1) = adjacent (raise (scaled n)) := by
  funext k
  cases k with
  | zero => simp [adjacent, scaled, raise]
  | succ k =>
    rw [scaled, row_odd_succ, adjacent, raise, raise, scaled, scaled, Nat.factorial_succ k]
    ring

private theorem scaled_even (n i : ℕ) : scaled (2*n) i = scaled (2*n+1) (i+1) := by
  rw [scaled, scaled, row_even_odd, Nat.factorial_succ]
  ring

theorem scaled_shape (n : ℕ) : Shape (scaled n) := by
  induction n using Nat.binaryRec with
  | zero =>
    constructor
    · intro i _
      simp [scaled]
    · intro i hi
      simp [scaled] at hi
  | bit b n ih =>
    have h : Shape (scaled (2*n+1)) := by
      rw [scaled_odd]
      exact adjacent_shape (raised ih)
    cases b with
    | true => rw [Nat.bit_true]; exact h
    | false =>
      rw [Nat.bit_false]
      constructor
      · intro i
        simp only [scaled_even]
        exact h.1 (i+1)
      · intro i
        simp only [scaled_even]
        exact h.2 (i+1)

theorem scaled_pos {n i : ℕ} (hi : i ≤ wt n) : 0 < scaled n i := by
  by_contra! hz
  have h : ∀ j, i ≤ j → scaled n j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j _ ih => exact (scaled_shape n).1 j ih
  have he := h (wt n) hi
  rw [scaled, row_last_eq] at he
  exact (Nat.mul_pos (Nat.factorial_pos _) (edge_pos n)).ne' he

theorem row_pos_iff (n i : ℕ) : 0 < row n i ↔ i ≤ wt n := by
  constructor
  · intro hp
    exact le_of_not_gt fun h => hp.ne' (row_vanish h)
  · intro hi
    have h := scaled_pos hi
    by_contra! hz
    rw [scaled, Nat.eq_zero_of_le_zero hz, mul_zero] at h
    omega

theorem strict_weighted {n i : ℕ} (hi : i+1 ≤ wt n) :
    (i+2)*row n i*row n (i+2) < (i+1)*row n (i+1)^2 := by
  have h := (scaled_shape n).2 i (scaled_pos hi)
  apply Nat.lt_of_mul_lt_mul_left (a:=(i+1)*i.factorial^2)
  calc
    _ = scaled n i * scaled n (i+2) := by
      unfold scaled
      rw [Nat.factorial_succ (i+1), Nat.factorial_succ i]
      ring
    _ < _ := h
    _ = _ := by rw [scaled, Nat.factorial_succ]; ring

theorem a379817_log_concave {n i : ℕ} (hi : i+1 ≤ wt n) :
    ((i:ℚ)+2)*a379817 n i*a379817 n (i+2) < ((i:ℚ)+1)*a379817 n (i+1)^2 := by
  simp only [a379817_eq_row]
  exact_mod_cast strict_weighted hi

end RowShape
end SequenceProofs
