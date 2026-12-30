module
public import WordBases.FoldEndsPeak

/-! The two boundary digits, expressed from their respective ends. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

abbrev outerPoint (p : State) := p.1=0 ∨ p.2=0

def border (z : ℝ) (k : ℕ) (p : State) := move z k (0,0) p

def rate (z : ℝ) (a : ℕ) := 2*z+((a:ℝ)-1)*z^2

theorem border_nn (hz : 0 < z) (k : ℕ) (p : State) : 0 ≤ border z k p :=
  move_nn hz.le ..

theorem border_eq (z : ℝ) {p : State} (hp : 0 < p.1+p.2) :
    border z 0 p = if outerPoint p then z else z^2 := by
  simp only [border,move,ready,past,edge,outerPoint]
  split_ifs <;> first | omega | simp

theorem border_le (hz : 0 < z) {p : State} (hp : 0 < p.1+p.2) (k : ℕ) :
    border z k p ≤ border z 0 p := by
  rw [border_eq z hp]
  simp only [border,move,ready,past,edge,outerPoint]
  split_ifs <;> first | omega | simp [hz.le]

theorem rate_pos (hz : 0 < z) (ha : 0 < a) : 0 < rate z a := by
  have : (1:ℝ) ≤ a := by exact_mod_cast ha
  unfold rate
  have := sub_nonneg.mpr this
  positivity

theorem rate_strict (hz : 0 < z) {a b : ℕ} (e : a < b) : rate z a < rate z b := by
  unfold rate
  have : (a:ℝ)<b := by exact_mod_cast e
  linarith only [mul_lt_mul_of_pos_right this (pow_pos hz 2)]

theorem rate_le (hz : 0 < z) (e : a ≤ b) : rate z a ≤ rate z b := by
  rcases eq_or_lt_of_le e with rfl|r
  · exact le_rfl
  exact (rate_strict hz r).le

theorem border_sum (z : ℝ) (ha : 0 < a) :
    ∑ p ∈ antidiagonal a, border z 0 p = rate z a := by
  have e : {p ∈ antidiagonal a | outerPoint p} = {(0,a),(a,0)} := by
    ext ⟨u,v⟩
    simp only [mem_filter,mem_antidiagonal,outerPoint,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  calc
    _ = ∑ p ∈ antidiagonal a, ((if outerPoint p then z-z^2 else 0)+z^2) := by
      refine sum_congr rfl (fun p hp => ?_)
      rw [border_eq z (by rw [mem_antidiagonal.mp hp];exact ha)]
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,e,sum_const,sum_const,Nat.card_antidiagonal,
        nsmul_eq_mul,nsmul_eq_mul]
      have h : (0,a)≠(a,0) := by simp [ha.ne']
      simp [h,rate]
      ring


def frame (z : ℝ) (k a : ℕ) := ∑ p ∈ antidiagonal a, border z k p

theorem frame_nn (hz : 0 < z) (k a : ℕ) : 0 ≤ frame z k a :=
  sum_nonneg (fun _ _ => border_nn hz ..)

theorem frame_le (hz : 0 < z) (ha : 0 < a) (k : ℕ) :
    frame z k a ≤ rate z a := by
  rw [frame,← border_sum z ha]
  exact sum_le_sum (fun _ hp => border_le hz (by rw [mem_antidiagonal.mp hp];exact ha) k)

theorem frame_lt (hz : 0 < z) (ha : 0 < a) (hk : 0 < k) :
    frame z k a < rate z a := by
  rw [frame,← border_sum z ha]
  refine sum_lt_sum (fun _ hp => border_le hz (by rw [mem_antidiagonal.mp hp];exact ha) k)
    ⟨(1,a-1),mem_antidiagonal.mpr (by simp;omega),?_⟩
  rw [border_eq z (by simp)]
  have h : ¬k < 1 := by omega
  simp [border,move,ready,past,edge,h]
  split <;> positivity

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
