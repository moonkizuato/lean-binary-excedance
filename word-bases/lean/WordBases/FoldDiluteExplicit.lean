module
public import WordBases.FoldDiluteMargin

/-! A conservative integer bound for the second switch. No numerical root finder enters the proof. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def secondN : ℕ := 7*10^26+1

theorem small_seven (h : secondN ≤ n) (p : 0 < x) (u : x ≤ 34/5) :
    Small 7 n (sample x n) ∧ cost 7*sample x n < 1/10000 := by
  have k : 7*(10:ℝ)^26+1 ≤ n := by exact_mod_cast h
  obtain ⟨a,b⟩ := sample_spec p (by unfold secondN at h; omega : 2 ≤ n)
  rw [scaled] at b
  have v : sample x n < 1/10^13 := by
    by_contra! t
    have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^13) t 2
    have e := mul_le_mul (show 7*(10:ℝ)^26 ≤ n-1 by linarith) l (by norm_num) (by linarith)
    linarith only [b,e,u]
  have w := pow_le_pow_left₀ a.le v.le 2
  refine ⟨⟨⟨a,by decide,by push_cast;linarith only [b,u,w],?_⟩,?_⟩,?_⟩ <;>
    norm_num [cost,ceiling] <;> linarith only [v]

theorem explicit_second (h : secondN ≤ n) :
    Segment n 2 ∧ 27/4-1/10000 < scaled n (threshold n 2) ∧
      scaled n (threshold n 2) < 27/4+1/10000 := by
  have hn : 2 ≤ n := by unfold secondN at h; omega
  have a : 0 < lowTest := by norm_num [lowTest]
  have b : lowTest < highTest := by norm_num [lowTest,highTest]
  obtain ⟨l,le⟩ := small_seven h a (by norm_num [lowTest])
  obtain ⟨u,ue⟩ := small_seven h (a.trans b) (by norm_num [highTest])
  have el := (sample_spec a hn).2
  have eu := (sample_spec (a.trans b) hn).2
  have f : Only n (sample lowTest n) 2 := by
    apply only_of_margin l.toRegime hn
    intro k p q
    rw [el]
    linarith only [le,low_margin k p q]
  have g : Only n (sample highTest n) 3 := by
    apply only_of_margin u.toRegime hn
    intro k p q
    rw [eu]
    linarith only [ue,high_margin k p q]
  obtain ⟨z,i,j,t⟩ := switch_between u hn l.pos (sample_increasing a b hn) f g
  refine ⟨⟨hn,fun r hr w => ?_⟩,?_,?_⟩
  · rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · exact (first_segment (by unfold secondN at h;omega : 1429155 ≤ n)).2 _ hr (le_refl 1)
    rw [t.value]
    exact t
  · rw [t.value]
    exact el.symm.trans_lt (scaled_mono hn l.pos i)
  rw [t.value]
  exact (scaled_mono hn t.pos j).trans_eq eu

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
