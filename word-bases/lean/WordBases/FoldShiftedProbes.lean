module
public import WordBases.FoldShiftedRate

/-! A single length works for all bounded translations in the weight. In this window only the two neighboring support counts can win. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem probe_range (hn : 2 ≤ n) (hr : 0 < r) (hx : |x| ≤ C)
    (p : C*sample (junction r) n < junction r) :
    0 < probe n r x ∧ probe n r x < 2*sample (junction r) n := by
  have t := length_pos hn
  obtain ⟨a,b⟩ := sample_spec (junction_pos hr) hn
  unfold scaled at b
  have e : C < ((n:ℝ)-1)*sample (junction r) n := by
    apply lt_of_mul_lt_mul_right _ a.le
    linarith only [p,b]
  obtain ⟨l,u⟩ := abs_le.mp hx
  have v := probe_eq hn r x
  constructor
  · apply lt_of_mul_lt_mul_left _ t.le
    linarith only [v,u,e]
  apply lt_of_mul_lt_mul_left _ t.le
  linarith only [v,l,e]

theorem probe_scaled (hn : 2 ≤ n) (hr : 0 < r) (hx : |x| ≤ C)
    (p : C*sample (junction r) n < junction r) :
    |scaled n (probe n r x)-junction r| ≤ 3*C*sample (junction r) n := by
  obtain ⟨a,b⟩ := sample_spec (junction_pos hr) hn
  have c := probe_eq hn r x
  obtain ⟨l,u⟩ := probe_range hn hr hx p
  have e : scaled n (probe n r x)-junction r =
      -x*(probe n r x+sample (junction r) n) := by
    unfold scaled at b ⊢
    linarith only [b,congrArg (fun y => y*(probe n r x+sample (junction r) n)) c]
  rw [e,abs_mul,abs_neg,abs_of_pos (add_pos l a)]
  exact (mul_le_mul_of_nonneg_right hx (add_pos l a).le).trans
    (by linarith only [mul_le_mul_of_nonneg_left u.le ((abs_nonneg x).trans hx)])

def LocalPair (n r : ℕ) (z : ℝ) : Prop := 0 < z ∧
  ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n → occupied ls=r+1 ∨ occupied ls=r+2

theorem probe_pair (hr : 0 < r) (hC : 0 < C) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : ℝ, |x| ≤ C → LocalPair n r (probe n r x) := by
  have p := junction_pos hr
  obtain ⟨δ,t,f⟩ := support_stable p.le
  obtain ⟨N,a,g⟩ := sample_small p
    (show 0 < min (junction r/C) (min (δ/2) (δ/(3*C))) by positivity)
  refine ⟨N,a,fun n e x h => ?_⟩
  have hn := a.trans e
  obtain ⟨u,v⟩ := lt_min_iff.mp (g n e)
  obtain ⟨i,j⟩ := lt_min_iff.mp v
  have w : C*sample (junction r) n < junction r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp u
  obtain ⟨l,m⟩ := probe_range hn hr h w
  have d : |scaled n (probe n r x)-junction r| < δ :=
    (probe_scaled hn hr h w).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < 3*C)).mp j)
  refine ⟨l,fun ls k y => ?_⟩
  obtain ⟨b,o,s⟩ := f n _ hn l (by linarith only [i,m]) d ls k y
  have := (junction_exact hr b).mp s
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
