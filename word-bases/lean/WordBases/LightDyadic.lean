module
public import WordBases.LightCutoff

/-! Control the cutoff using dyadic integers. Each refinement doubles the dominant exponent. Its bit-length cost adds only a linear correction. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

def exponent (w i : ℕ) := 2^i*(4*w+20)

theorem bit_cost (hw : b<2^w) (hk : 0<k) (h : k≤2^exponent w i) :
    bits (power b k)≤2^(i+w+6) := by
  let e := exponent w i
  have a : 2*power b k<2^(2*e+w+4) := by
    unfold power
    calc
      _ < 2*((2*2^e)*(2*2^e)*(2*2^w)) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_le_of_lt
          (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.mul_le_mul_left 2 h))
          (by omega) (by positivity)) (by decide)
      _ = _ := by rw [show 2*e+w+4=e+e+w+4 by omega];simp only [pow_add];ring
  have l := Nat.log_lt_of_lt_pow (show 2*power b k ≠ 0 from
    (Nat.mul_pos (by decide) (power_pos b hk)).ne') a
  have t : 2*e+w+4≤2^(i+w+6) := by
    unfold e exponent
    have v : 1≤2^i := Nat.one_le_two_pow
    have u : w<2^w := Nat.lt_two_pow_self
    rw [pow_add,pow_add]
    have y := Nat.mul_le_mul_left (2^i) (show w+1≤2^w by omega)
    norm_num
    nlinarith
  exact le_trans (show bits (power b k)≤2*e+w+4 from l) t

theorem advance (hw : b<2^w) (hk : 0<k) (h : k*2^(i+2*w+10)≤2^exponent w i) :
    update b k*2^(i+1+2*w+10) ≤ 2^exponent w (i+1) := by
  have c := bit_cost hw hk ((Nat.le_mul_of_pos_right _ (by positivity)).trans h)
  calc
    _ ≤ (2*k*(2*k)*(2*2^w)*2^(i+w+6))*2^(i+1+2*w+10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega : 2*b+1≤2*2^w)) c)
    _ = (k*2^(i+2*w+10))^2 := by simp only [pow_add];ring
    _ ≤ (2^exponent w i)^2 := Nat.pow_le_pow_left h 2
    _ = _ := by rw [← pow_mul];congr 1;unfold exponent;rw [pow_succ];ring

theorem radius_next (b d k : ℕ) : radius b (d+1) k=update b (radius b d k) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => exact ih _

theorem radius_bound (hw : b<2^w) (i : ℕ) :
    radius b i (2*(b+1)) * 2^(i+2*w+10) ≤ 2^exponent w i := by
  induction i with
  | zero =>
    rw [radius]
    have l : 2*(b+1)≤2^(w+1) := by rw [pow_succ];omega
    exact (Nat.mul_le_mul_right _ l).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by simp [exponent];omega))
  | succ i ih =>
    rw [radius_next]
    exact advance hw (lt_of_lt_of_le (by omega) (grow b i (by omega))) ih

theorem limit_bound (hw : b<2^w) : limit b≤2^exponent w b := by
  have r := radius_bound hw b
  have s : 2*w+1≤exponent w b := by
    have := Nat.le_mul_of_pos_left (4*w+20) (by positivity : 0<2^b)
    unfold exponent
    omega
  refine max_le ((Nat.le_mul_of_pos_right _ (by positivity)).trans r) ?_
  calc
    2*b*(b+1) ≤ 2*2^w*2^w := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw.le) hw
    _ = 2^(2*w+1) := by rw [pow_succ,two_mul w,pow_add];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) s

theorem log_bound (h : n<limit b) : Nat.log 2 n<2^b*(4*Nat.log 2 b+24) := by
  by_cases hn : n=0
  · subst n
    rw [Nat.log_zero_right]
    positivity
  have t := limit_bound (Nat.lt_pow_succ_log_self (b:=2) (by decide) b)
  apply lt_of_lt_of_eq (Nat.log_lt_of_lt_pow hn (h.trans_le t))
  unfold exponent
  rw [Nat.succ_eq_add_one]
  ring

theorem log_log_bound (h : n<limit b) :
    Nat.log 2 (Nat.log 2 n)≤b+Nat.log 2 (4*Nat.log 2 b+24) := by
  by_cases l : Nat.log 2 n=0
  · rw [l,Nat.log_zero_right];omega
  have f := (log_bound h).trans (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (b:=2) (by decide) _) (by positivity))
  rw [← pow_add] at f
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow l f)

theorem necessary_dyadic (h : (added 0 q k).Nonempty) :
    Nat.log 2 (Nat.log 2 (q+(k+1)))≤2*q+3+Nat.log 2 (4*Nat.log 2 (2*q+3)+24) := by
  apply log_log_bound
  by_contra! l
  exact (lt_irrefl q) (necessary l h)

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
