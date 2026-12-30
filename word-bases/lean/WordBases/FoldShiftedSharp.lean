module
public import WordBases.FoldShiftedSeven

/-! The first remainder really has order the inverse length to the three halves. Explicit positive lower and upper constants work from the first guaranteed crossing onward. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem first_bracket (h : 1429155 ≤ n) :
    Switch n 1 (threshold n 1) ∧
    5 < scaled n (threshold n 1) ∧ threshold n 1 < sample (junction 1) n ∧
    sample (junction 1) n < 1 := by
  have a : 2 ≤ n := by omega
  have b : 3 ≤ n := by omega
  have q := junction_pos (by decide : 0 < 1)
  obtain ⟨u,v⟩ := sample_spec q a
  rw [first_threshold h]
  obtain ⟨p,l,_⟩ := SparseEnds.crossing_spec h
  have s := endpoint_switch h
  have low : SparseEnds.crossing n ≤ 1/32 := by linarith
  have d := endpoint_large p low (scaled_nonneg (by omega : 1 ≤ n) _)
    (endpoint_residual s low b).1
  have j := (endpoint_shift s low b).2
  refine ⟨s,d,scale_lt a u ?_,scale_lt a zero_lt_one ?_⟩
  · linarith only [v,j,mul_lt_mul_of_pos_right initial_bounds.1 p,
      mul_lt_mul_of_pos_right l p,p]
  rw [v,scaled,one_pow,mul_one]
  have g : (1429155:ℝ) ≤ n := by exact_mod_cast h
  linarith only [g,small_junction.2]

theorem first_sharp (h : 1429155 ≤ n) :
    sample (junction 1) n < advance 1-travel n 1 ∧
      advance 1-travel n 1 < 4*sample (junction 1) n := by
  obtain ⟨s,x,b,a⟩ := first_bracket h
  have l : threshold n 1 ≤ 1/32 := by
    rw [first_threshold h]
    linarith only [(SparseEnds.crossing_spec h).2.1]
  have hn : 2 ≤ n := by omega
  have p := length_pos hn
  have u := s.pos
  obtain ⟨v,e⟩ := sample_spec (junction_pos (by decide : 0 < 1)) hn
  have q := advance_pos 1
  have i : 3 < advance 1 ∧ advance 1 < 7/2 := by
    rw [advance,slope,ite_eq_left rfl]
    constructor <;> linarith [initial_bounds.1,initial_bounds.2]
  have j : 9 < advance 1^2 ∧ advance 1^2 < 13 := by
    constructor <;> nlinarith [i.1,i.2]
  let w := ((n:ℝ)-1)*(threshold n 1+sample (junction 1) n)+advance 1
  have m : 0 < w := by unfold w;positivity
  have y := scaled_mono hn u b
  rw [e] at y
  have k := completed hn (by decide : 0 < 1) (threshold n 1)
  change _*w=_ at k
  rw [show slope 1=initial by rfl] at k
  obtain ⟨l₁,l₂⟩ := endpoint_shift s l (by omega)
  have b₁ : 19 < offset n 1 (threshold n 1)*w := by
    unfold scaled at x
    linarith only [j.1,x,k,mul_lt_mul_of_pos_left l₁ p]
  have b₂ : offset n 1 (threshold n 1)*w < 37 := by
    unfold scaled at y
    linarith only [j.2,y,k,small_junction.2,mul_lt_mul_of_pos_left l₂ p]
  have t : 10 < sample (junction 1) n*w ∧ sample (junction 1) n*w < 16 := by
    unfold scaled at x e
    unfold w
    constructor
    · linarith only [x,e,small_junction.1,mul_pos v q,
        mul_lt_mul_of_pos_right b (mul_pos p u)]
    linarith only [e,small_junction.2,i.2,mul_lt_mul_of_pos_left a q,
      mul_lt_mul_of_pos_right b (mul_pos p v)]
  rw [show advance 1-travel n 1=offset n 1 (threshold n 1) by unfold offset travel;ring]
  constructor
  · apply lt_of_mul_lt_mul_right _ m.le
    linarith only [t.2,b₁]
  apply lt_of_mul_lt_mul_right _ m.le
  linarith only [t.1,b₂]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
