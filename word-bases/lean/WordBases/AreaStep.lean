module
public import WordBases.OddLead

/-! The last two coordinates of a moving pair have a strictly growing
determinant after the first two exceptional states. -/
@[expose] public section
namespace WordBases.Window.Head

def area (x y : Row) : ℤ := x.2.2*y.2.1-x.2.1*y.2.2

def excess (x y : Row) : ℤ := area x y - (x.2.1+y.2.1)

structure Ready (x y : Row) : Prop where
  zero : x.1 = 0
  lower : 2 ≤ x.2.1
  last : 1 ≤ x.2.2
  upper : 3 ≤ y.1
  residue : Three y
  positive : 0 < area x y
  margin : -4 ≤ excess x y

variable {x y : Row} {k : ℕ}

private theorem cubic (k : ℕ) :
    3*(k:ℤ)*tetra (k+1) = 2*tri (k+1)*tri k := by
  have c := congrArg (fun n : ℤ => n*k) (common k)
  have b := congrArg (fun n : ℤ => n*tri k) (twice (k+1))
  push_cast at b
  linarith

theorem advance_area (k : ℕ) (x y : Row) (h : x.1 = 0) :
    3*area (gap k x) (gap k y) =
      3*k*(k-1:ℤ)*area x y +
      tri (k+1)*y.1*(3*(k-1:ℤ)*x.2.2 + tri k*x.2.1) := by
  simp only [area,gap,h,mul_zero,zero_add]
  have hc := congrArg (fun n : ℤ => n*x.2.1*y.1) (cubic k)
  linarith

theorem advance_excess (k : ℕ) (x y : Row) (h : x.1 = 0) :
    3*excess (gap k x) (gap k y) =
      3*k*excess x y + 3*k*(k-2:ℤ)*area x y +
      tri (k+1)*y.1*(3*(k-1:ℤ)*x.2.2 + tri k*x.2.1 - 3) := by
  have e := advance_area k x y h
  unfold excess
  rw [mul_sub,e]
  simp only [gap,h,mul_zero,zero_add]
  ring

theorem tri_min (hk : 2 ≤ k) : 1 ≤ tri k ∧ (k:ℤ) ≤ tri (k+1) := by
  have q := twice k
  rw [show tri (k+1)=tri k + k by rfl]
  have bound : (2:ℤ) ≤ k := by omega
  constructor <;> nlinarith

private theorem product_margin (h : Ready x y) (hk : 2≤k) :
    0 < tri (k+1)*y.1*(3*(k-1:ℤ)*x.2.2 + tri k*x.2.1 - 3) := by
  obtain ⟨a,b⟩ := tri_min hk
  have h1 := mul_le_mul_of_nonneg_left h.last (show 0≤3*(k-1:ℤ) by omega)
  have h2 := mul_le_mul_of_nonneg_left h.lower (show 0≤tri k by omega)
  have p : 0 < (k:ℤ) := by omega
  have hy := h.upper
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

theorem large_next (h : Ready x y) (hk : 2 ≤ k) (ok : 0 ≤ excess x y) :
    0 < excess (gap k x) (gap k y) := by
  have a := mul_nonneg (show 0 ≤ 3*(k:ℤ) by omega) ok
  have b := mul_nonneg (mul_nonneg (show 0 ≤ 3*(k:ℤ) by omega)
    (show 0 ≤ (k-2:ℤ) by omega)) h.positive.le
  linarith only [a,b,advance_excess k x y h.zero,product_margin h hk]

theorem high_next (h : Ready x y) (hk : 3 ≤ k) :
    0 < excess (gap k x) (gap k y) := by
  have hk2 : 2≤k := by omega
  obtain ⟨t,b⟩ := tri_min hk2
  have lo : 3 ≤ tri k := by
    have q := twice k
    have e : (3:ℤ) ≤ k := by omega
    nlinarith
  have u := mul_le_mul_of_nonneg_left h.last (show 0≤3*(k-1:ℤ) by omega)
  have v := mul_le_mul_of_nonneg_left h.lower (show 0≤tri k by omega)
  have m : 9 ≤ 3*(k-1:ℤ)*x.2.2 + tri k*x.2.1 - 3 := by omega
  have base := mul_le_mul_of_nonneg_left h.upper (show 0≤tri (k+1) by omega)
  have a := mul_le_mul_of_nonneg_left h.margin (show 0 ≤ 3*(k:ℤ) by omega)
  have d := mul_nonneg (mul_nonneg (show 0 ≤ 3*(k:ℤ) by omega)
    (show 0 ≤ (k-2:ℤ) by omega)) h.positive.le
  have c := mul_le_mul_of_nonneg_left m (show 0 ≤ tri (k+1)*y.1 by omega)
  have kp : (0:ℤ)<k := by omega
  linarith only [advance_excess k x y h.zero,a,base,b,c,d,kp]

theorem advance_ready (h : Ready x y) (hk : 2 ≤ k)
    (e : 0 < excess (gap k x) (gap k y)) :
    Ready (gap k x) (gap k y) := by
  obtain ⟨a,b⟩ := tri_min hk
  have p : 0 < (k:ℤ) := by omega
  have q := mul_nonneg (mul_nonneg (show 0 ≤ 3*(k:ℤ) by omega)
    (show 0 ≤ (k-1:ℤ) by omega)) h.positive.le
  have t := mul_pos (show 0 < tri (k+1) by omega) (show 0 < y.1 by have := h.upper; omega)
  have m := product_margin h hk
  refine ⟨?_,?_,?_,?_,h.residue.gapped _,?_,by omega⟩
  · simp [gap,h.zero]
  · simp only [gap,h.zero,mul_zero,zero_add]
    have := mul_le_mul_of_nonneg_left h.lower p.le
    omega
  · simp only [gap,h.zero,mul_zero,zero_add]
    have := mul_le_mul_of_nonneg_left h.lower (show 0 ≤ tri k by omega)
    have := mul_le_mul_of_nonneg_left h.last (show 0 ≤ (k-1:ℤ) by omega)
    omega
  · simp only [gap]
    have := mul_le_mul_of_nonneg_left h.upper (show 0 ≤ (k+1:ℤ) by omega)
    omega
  · linarith only [advance_area k x y h.zero,q,t,m]

end WordBases.Window.Head
