module
public import WordBases.FoldShiftedSecond

/-! At the old sufficient length the second limiting tie is already resolved in favor of exactly four positive sites. The advance loses less than 350 sample weights from two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem second_advance (h : secondN ≤ n) :
    2-350*sample (junction 2) n < travel n 2 ∧
    threshold n 2 < sample (junction 2) n := by
  obtain ⟨hn,s,t,p,l⟩ := second_data h
  have a : 2 ≤ n := by omega
  have q := length_pos a
  have u := s.pos
  have g := second_upper s t.toRegime hn p (by linarith)
  obtain ⟨v,e⟩ := sample_spec (junction_pos (by decide : 0 < 2)) a
  have b : threshold n 2 < sample (junction 2) n := by
    apply scale_lt a v
    rw [e]
    linarith only [g,mul_lt_mul_of_pos_right l u,u]
  refine ⟨?_,b⟩
  have f : advance 2=2 := by norm_num [advance,slope]
  have j : slope 2=4 := by norm_num [slope]
  let w := ((n:ℝ)-1)*(threshold n 2+sample (junction 2) n)+advance 2
  have m : 0 < w := by unfold w;rw [f];positivity
  have c : offset n 2 (threshold n 2)*w ≤ 2356 := by
    have k := scaled_size t.toRegime
    have x := completed a (by decide : 0 < 2) (threshold n 2)
    change _*w=_ at x
    rw [x,j,f]
    unfold scaled at k
    push_cast at k
    linarith only [k,mul_le_mul_of_nonneg_left g q.le]
  have d : 2356 < 350*sample (junction 2) n*w := by
    have i : ((n:ℝ)-1)*sample (junction 2) n < w := by
      unfold w
      linarith only [f,mul_pos q u]
    unfold scaled at e
    have h₁ := e.trans junction_two
    linarith only [h₁,mul_lt_mul_of_pos_left i v]
  have y := lt_of_mul_lt_mul_right (c.trans_lt d) m.le
  unfold offset at y
  unfold travel
  linarith only [f,y]

theorem second_four (h : secondN ≤ n) :
    Only n (sample (junction 2) n) 3 := by
  obtain ⟨hn,s,_⟩ := second_data h
  have a : 2 ≤ n := by omega
  have p := junction_pos (by decide : 0 < 2)
  obtain ⟨v,w⟩ := small_seven h p (by rw [junction_two];norm_num)
  have u := (sample_spec p a).2
  intro ls g f
  have lower := s.after _ (second_advance h).2 _ g f
  obtain ⟨k,_,e,l⟩ := active v.toRegime a g f
  by_contra! bad
  have o := remote p (by rw [junction_two];norm_num) (by omega : 4 ≤ k)
  have t : branch (junction 2) 4+1/10000 < branch (junction 2) 3 := by
    norm_num [junction_two,branch,term]
  rw [u] at l
  linarith only [o,t,w,l,(envelope_spec p.le).1 3]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
