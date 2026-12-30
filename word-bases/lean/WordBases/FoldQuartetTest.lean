module
public import WordBases.FoldQuartetLimits

/-! A single quadratic compares the adjacent four-site candidates. The other comparison determines the position relative to the second switch. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def jumpTest (z : ℝ) (a b : ℕ) :=
  -6+4*((b:ℝ)-2*a)*z+((2*(a:ℝ)-1)*b-2*(a:ℝ)^2)*z^2

theorem gap_difference (h : Zone n z) :
    value n z (center n z+1)-value n z (center n z) =
      z^4*jumpTest z (center n z) (gapSize n (center n z)) := by
  have r := (slots h).2.1
  have p : gapSize n (center n z+1)+2=gapSize n (center n z) := by
    unfold gapSize at *
    omega
  have e : (gapSize n (center n z+1):ℝ)=(gapSize n (center n z):ℝ)-2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast p
  unfold value
  rw [balanced_score,balanced_score,e,jumpTest,rate,rate]
  push_cast
  ring

theorem left_gap (h : Zone n z) :
    value n z (center n z)=four n z ↔
      jumpTest z (center n z) (gapSize n (center n z)) ≤ 0 := by
  rw [four,eq_comm,max_eq_left_iff,← sub_nonpos, gap_difference h]
  constructor
  · intro q
    by_contra! p
    exact q.not_gt (mul_pos (pow_pos h.pos 4) p)
  exact fun q => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h.pos.le _) q

theorem right_gap (h : Zone n z) :
    value n z (center n z+1)=four n z ↔
      0 ≤ jumpTest z (center n z) (gapSize n (center n z)) := by
  rw [four,eq_comm,max_eq_right_iff,← sub_nonneg,gap_difference h]
  exact mul_nonneg_iff_of_pos_left (pow_pos h.pos 4)

theorem test (h : startN ≤ n) (c : Zone n z) :
    (z < threshold n 2 ↔ four n z < splitValue z n) ∧
    (z=threshold n 2 ↔ four n z=splitValue z n) ∧
    (threshold n 2 < z ↔ splitValue z n < four n z) := by
  have s := (second h).1
  have t : z=threshold n 2 ↔ four n z=splitValue z n := by
    constructor
    · rintro rfl
      exact ((tie c).mp s).symm
    exact fun e => ((tie c).mpr e.symm).value.symm
  have a : z < threshold n 2 → four n z < splitValue z n := by
    intro u
    by_contra! bad
    obtain ⟨ls,g,f,k⟩ := (four_iff c).mpr bad
    have := s.before z c.pos u ls g f
    omega
  have b : threshold n 2 < z → splitValue z n < four n z := by
    intro u
    by_contra! bad
    obtain ⟨ls,g,f,k⟩ := (three_iff c).mpr bad
    have := s.after z u ls g f
    omega
  refine ⟨⟨a,fun p => ?_⟩,t,⟨b,fun p => ?_⟩⟩
  · rcases lt_trichotomy z (threshold n 2) with u|u|u
    · exact u
    · exact (p.ne (t.mp u)).elim
    exact (p.not_ge (b u).le).elim
  rcases lt_trichotomy z (threshold n 2) with u|u|u
  · exact (p.not_ge (a u).le).elim
  · exact (p.ne' (t.mp u)).elim
  exact u

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
