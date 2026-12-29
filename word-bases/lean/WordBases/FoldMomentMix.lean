module
public import WordBases.FoldMomentCells

/-! Nonnegative linear combinations of the binomial moments attain their largest value at the same vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def poly (f : ℕ → ℕ) (n d : ℕ) := ∑ k ∈ range (n+1), f k * d.choose k
def mixture (f : ℕ → ℕ) (v : List ℕ) :=
  ∑ p ∈ choices 0 0 0 v, poly f v.length (common p.1 p.2)
def majorant (f : ℕ → ℕ) (n : ℕ) := ∑ k ∈ range (n+1), f k * coeff k n

theorem mix_sum (f v) :
    mixture f v = ∑ k ∈ range (v.length+1), f k * count k 0 0 0 v := by
  unfold mixture poly count
  rw [sum_comm]
  simp only [mul_sum]

theorem mix_value (f n) :
    mixture f (List.replicate n 2)=majorant f n := by
  rw [mix_sum,List.length_replicate,majorant]
  simp only [value]

theorem mix_le (f v) : mixture f v ≤ majorant f v.length := by
  rw [mix_sum,majorant]
  exact sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (le ..))

theorem mix_lt {f : ℕ → ℕ} {v : List ℕ}
    (pos : 0<f 0) (ne : v≠List.replicate v.length 2) :
    mixture f v < majorant f v.length := by
  rw [mix_sum,majorant]
  apply sum_lt_sum (fun _ _ => Nat.mul_le_mul_left _ (le ..))
  refine ⟨0,mem_range.mpr (by omega),Nat.mul_lt_mul_of_pos_left ?_ pos⟩
  rw [plain,base]
  exact lt_of_le_of_ne (sharp v).1 (fun h => ne ((sharp v).2.mp h))

theorem mix_sharp {f : ℕ → ℕ} (v) (pos : 0<f 0) :
    mixture f v=majorant f v.length ↔ v=List.replicate v.length 2 := by
  constructor
  · intro h
    by_contra ne
    exact (mix_lt pos ne).ne h
  · intro h
    exact (congrArg (mixture f) h).trans (mix_value ..)

def tilt (a b n k : ℕ) := (a-b)^k*b^(n-k)

theorem tilt_poly (h : b≤a) (l : d≤n) :
    poly (tilt a b n) n d = a^d*b^(n-d) := by
  have e : a^d = ∑ j ∈ range (d+1), (a-b)^j*b^(d-j)*d.choose j := by
    have p := add_pow (a-b) b d
    rw [Nat.sub_add_cancel h] at p
    simpa using p
  rw [poly,e,sum_mul]
  symm
  refine (sum_congr rfl (g:=fun j => tilt a b n j*d.choose j) ?_).trans ?_
  · intro j hj
    have := mem_range.mp hj
    rw [tilt,show n-j=d-j+(n-d) by omega,pow_add]
    ring
  refine sum_subset (range_mono (by omega)) ?_
  intro j hj ne
  rw [mem_range] at ne
  rw [Nat.choose_eq_zero_of_lt (by omega : d<j),mul_zero]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
