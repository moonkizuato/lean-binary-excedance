module
public import WordBases.FoldSpaceContinuity

/-! At a crossing the two optimal spacings are k and k plus one. The crossing base and weight decrease strictly with the index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def crossing (k : ℕ) : ℝ := if h : 0<k then (cross_point h).choose else 1

def threshold (k : ℕ) : ℝ :=
  root 2 ((crossing k^k)^2/((k:ℝ)*crossing k^k+2))

theorem crossing_spec (hk : 0<k) :
    1<crossing k ∧ crossing k<2 ∧ cross (crossing k) k=0 := by
  rw [crossing,dite_eq_left hk]
  exact (cross_point hk).choose_spec

theorem threshold_spec (hk : 0<k) :
    0<threshold k ∧ residue (threshold k) (crossing k) k=0 := by
  have p := zero_lt_one.trans (crossing_spec hk).1
  have d : 0<(k:ℝ)*crossing k^k+2 := by positivity
  have r : 0<threshold k ∧ threshold k^2=(crossing k^k)^2/((k:ℝ)*crossing k^k+2) :=
    root_spec (by decide) (by positivity)
  refine ⟨r.1,?_⟩
  have e := (eq_div_iff d.ne').mp r.2
  unfold residue
  linarith only [e]

theorem threshold_rate (hk : 0<k) : rho (threshold k)=crossing k := by
  obtain ⟨p,_,e⟩ := crossing_spec hk
  obtain ⟨q,r⟩ := threshold_spec hk
  have g : Pivot (crossing k) k :=
    ⟨hk,Or.inr (((cross_index p).monotone (Nat.sub_le k 1)).trans e.le),e.ge⟩
  exact le_antisymm ((rho_le q (zero_lt_one.trans p)).mpr ((single_test p g).mpr r.ge))
    ((le_rho q (zero_lt_one.trans p)).mpr ⟨k,hk,sub_nonpos.mp r.le⟩)

theorem threshold_pair (hk : 0<k) :
    base (threshold k) k=rho (threshold k) ∧
    base (threshold k) (k+1)=rho (threshold k) := by
  obtain ⟨p,_,e⟩ := crossing_spec hk
  obtain ⟨q,r⟩ := threshold_spec hk
  rw [threshold_rate hk,← zero_iff q hk (zero_lt_one.trans p),
      ← zero_iff q (Nat.succ_pos k) (zero_lt_one.trans p),residue_step,r,e]
  simp

theorem base_growth {y : ℝ} (hz : 0<z) (hy : z<y) (hk : 0<k) : base z k < base y k := by
  obtain ⟨bp,e⟩ := base_spec (hz.trans hy) hk
  rw [base_lt hz hk bp,(score_zero y bp k).mp e]
  have t := pow_lt_pow_left₀ hy hz.le (by decide : 2≠0)
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.le (Nat.cast_nonneg _))
      (pow_pos bp k).le) (mul_lt_mul_of_pos_left t (by norm_num))

theorem rho_growth {y : ℝ} (hz : 0<z) (hy : z<y) : rho z < rho y := by
  obtain ⟨i,hi,e⟩ := (spacing_formula hz).2
  rw [← e]
  exact (base_growth hz hy hi).trans_le ((spacing_formula (hz.trans hy)).1 i hi)

theorem crossing_order (hk : 0<k) (h : k<j) : crossing j < crossing k := by
  obtain ⟨p,_,e⟩ := crossing_spec hk
  obtain ⟨q,_,f⟩ := crossing_spec (hk.trans h)
  have a := (cross_index p) h
  rw [e] at a
  by_contra! bad
  rcases lt_or_eq_of_le bad with g|g
  · exact ((a.trans (cross_base (hk.trans h) p.le g)).ne f.symm)
  rw [g,f] at a
  exact lt_irrefl _ a

theorem threshold_order (hk : 0<k) (h : k<j) : threshold j < threshold k := by
  have t := crossing_order hk h
  rw [← threshold_rate hk,← threshold_rate (hk.trans h)] at t
  by_contra! bad
  rcases lt_or_eq_of_le bad with g|g
  · exact t.not_ge (rho_growth (threshold_spec hk).1 g).le
  rw [g] at t
  exact lt_irrefl _ t

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
