module
public import WordBases.LightPowers

/-! A gap of more than a fixed fraction of the width forces exponential growth. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

theorem ratio (l : v≤u) (h : 2*u≤n) :
    (n-v)^(u-v)*n.choose v ≤ u^(u-v)*n.choose u := by
  have e : u-v≤u := by omega
  have cmp := Triple.compare_pow e (show u≤n-v by omega)
  rw [Nat.choose_symm l] at cmp
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos l)
  calc
    _ = n.choose v*((n-v)^(u-v)*u.choose v) := by ring
    _ ≤ n.choose v*(u^(u-v)*(n-v).choose (u-v)) := Nat.mul_le_mul_left _ cmp
    _ = _ := by rw [mul_left_comm, mul_assoc (u^(u-v)), Nat.choose_mul l]

theorem big_gap (hk : 0<k) (l : v<u) (h : 2*u≤n) (wide : n≤k*(u-v)) :
    2^(u-v)*n.choose v^k ≤ n.choose u^k := by
  have w : (k+1)*u ≤ k*(n-v) := by
    have he : 2*u-v=u+(u-v) := by omega
    have g := Nat.mul_le_mul_left k (show 2*u-v ≤ n-v by omega)
    rw [he,mul_add] at g
    rw [add_mul,one_mul]
    omega
  let d := u-v
  have f : (k+1)^d*n.choose v ≤ k^d*n.choose u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<u^d by exact pow_pos (by omega) _)
    calc
      _ = ((k+1)*u)^d*n.choose v := by rw [mul_pow];ring
      _ ≤ (k*(n-v))^d*n.choose v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w d)
      _ = k^d*((n-v)^d*n.choose v) := by rw [mul_pow,mul_assoc]
      _ ≤ k^d*(u^d*n.choose u) := Nat.mul_le_mul_left _ (ratio l.le h)
      _ = _ := by ring
  have b := Nat.pow_le_pow_left f k
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm d k] at b
  have g := Nat.pow_le_pow_left (gain hk) d
  rw [mul_pow,← pow_mul,← pow_mul] at g
  apply Nat.le_of_mul_le_mul_right _ (show 0<k^(k*d) by positivity)
  calc
    _ = (2^d*k^(k*d))*n.choose v^k := by unfold d;ring
    _ ≤ _ := (Nat.mul_le_mul_right _ g).trans b
    _ = _ := by ring

def power (b k : ℕ) := (2*k)*(2*k)*(2*b+1)
def update (b k : ℕ) := power b k * bits (power b k)

theorem scale (b : ℕ) (hk : 0<k) : 2*k ≤ update b k := by
  unfold update power bits
  exact (Nat.le_mul_of_pos_right _ (show 0<2*k by omega)).trans
    ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem shrink (hk : 0<k) (l : v<u) (hi : u≤m) (h : 2*m≤n)
    (g : update b k*(m-u)≤n) (jump : n.choose u≤r*n.choose v)
    (bound : r^power b k≤2^(n*(2*b+1))) : k*(m-v)≤n := by
  by_contra! bad
  have close := (Nat.mul_le_mul_right _ (scale b hk)).trans g
  have far : n < (2*k)*(u-v) := by
    rw [show m-v=(m-u)+(u-v) by omega,mul_add] at bad
    rw [mul_assoc] at close ⊢
    omega
  have est := big_gap (show 0<2*k by omega) l (by omega : 2*u≤n) far.le
  have f := Nat.pow_le_pow_left jump (2*k)
  rw [mul_pow] at f
  have y := Nat.le_of_mul_le_mul_right (est.trans f)
    (show 0<n.choose v^(2*k) from pow_pos (Nat.choose_pos (by omega)) _)
  have z := Nat.pow_le_pow_left y (2*k*(2*b+1))
  rw [← pow_mul,← pow_mul,← mul_assoc (2*k) (2*k),← power] at z
  have ord : n*(2*b+1)<(u-v)*(2*k*(2*b+1)) :=
    (Nat.mul_lt_mul_of_pos_right far (by omega : 0<2*b+1)).trans_eq (by ring)
  exact (not_lt_of_ge (z.trans bound)) (Nat.pow_lt_pow_right (by decide) ord)

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
