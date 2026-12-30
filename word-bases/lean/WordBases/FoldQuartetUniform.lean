module
public import WordBases.FoldQuartetVolume

/-! Uniform support estimate with a numerical constant, for all ranks, in the scaled interval from zero to seven. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem Budget.skip (c : Budget n z (i+1) ls) : Budget n z i (0::ls) := by
  have g (D : Finset State) :
      SparseEnds.volume z i (0::ls) D=SparseEnds.volume z (i+1) ls D := by
    simp only [SparseEnds.volume,flow_zero]
  constructor
  · intro s
    rw [g]
    exact c.full s
  · intro j e s
    rw [g,occupied,ite_eq_left rfl,zero_add]
    exact c.cut j (by omega) s
  intro a b
  rw [flow_zero,occupied,ite_eq_left rfl,zero_add]
  exact c.row a b

theorem budget (h : Band n z) (e : i+ls.length=n) : Budget n z i ls := by
  induction ls generalizing i with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at e
    subst i
    exact Budget.first h
  | cons w ls ih =>
    rw [List.length_cons] at e
    have c := ih (show i+1+ls.length=n by omega)
    rcases Nat.eq_zero_or_pos w with rfl|p
    · exact c.skip
    exact c.step h (by omega) p

theorem uniform (h : Band n z) (g : ls.length=n) (e : occupied ls=r+1) (hr : 2 ≤ r) :
    mass z ls/z^2 ≤ term (scaled n z) r+9004*z := by
  obtain ⟨i,w,l,hw,f,rfl⟩ := SparseEnds.extract e
  simp only [List.length_append,List.length_replicate,List.length_cons] at g
  have hn : i < n := by omega
  have hz := h.pos
  have c := budget h (show i+1+l.length=n by omega)
  have d := c.cut i (by omega) (0+0+w)
  have p := row_step hz hw (Dilute.single_nn 2 hz _) c.row 0 0
  rw [f] at d p
  have q : Dilute.single 2 z r = 22*z^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hr
    norm_num [Dilute.single,ceiling]
  rw [q] at p
  rw [mass_flow,zeros,zero_add,div_le_iff₀ (pow_pos hz 2)]
  have a := term_le (distance_nonneg z hn) (below_scaled z n i) r
  have b := mul_le_mul_of_nonneg_left (cap_bounds (distance_nonneg z hn) (h.le i)).2 hz.le
  have u : SparseEnds.volume z (i+1) l (SparseEnds.cut (0+0+w) i) ≤
      term (scaled n z) r+8960*z := by
    unfold bound at d
    linarith only [a,b,d]
  linarith only [p,mul_le_mul_of_nonneg_left u (sq_nonneg z)]

theorem Band.scaled_le (h : Band n z) : scaled n z ≤ 7 := by
  unfold scaled
  linarith only [h.size,sq_nonneg z]

theorem Band.half (h : Band n z) : Regime 2 n (z/2) := by
  have hz := h.pos
  refine ⟨by positivity,by decide,?_,?_⟩
  · push_cast
    linarith only [h.size]
  norm_num [ceiling]
  linarith only [h.low]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
