module
public import WordBases.FoldQuartetBracket

/-! An explicit sufficient length for the second switch, including its full interval of influence at smaller and larger positive weights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem second (h : startN ≤ n) :
    Switch n 2 (threshold n 2) ∧ Zone n (threshold n 2) ∧
      leftX < scaled n (threshold n 2) ∧ scaled n (threshold n 2) < junction 2 := by
  have h₀ := long h
  have hn : 2 ≤ n := by omega
  have p : 0 < leftX := by norm_num [leftX]
  have u : leftX < junction 2 := by norm_num [leftX,junction_two]
  obtain ⟨l,r⟩ := bracket h
  obtain ⟨x,e⟩ := sample_spec p hn
  obtain ⟨y,f⟩ := sample_spec (p.trans u) hn
  have g := sample_increasing p u hn
  have a := l.wins x
  have b := r.wins y
  have q := (in_zone h y (u.le.trans_eq f.symm) f.le).down
  have d : bestAt n 3 (sample leftX n) < bestAt n 2 (sample leftX n) := by
    rw [(wins_iff x).mp a]
    refine lt_of_le_of_ne (bestAt_le x n _) (fun t => ?_)
    have := l.unique ((wins_iff x).mpr t)
    omega
  have k : bestAt n 2 (sample (junction 2) n) < bestAt n 3 (sample (junction 2) n) := by
    rw [(wins_iff y).mp b]
    refine lt_of_le_of_ne (bestAt_le y n _) (fun t => ?_)
    have := r.unique ((wins_iff y).mpr t)
    omega
  obtain ⟨z,v,w,j⟩ := intermediate (a.nonempty x) (b.nonempty y) x g q d k
  have hz := x.trans v
  have lower := e.symm.trans_lt (scaled_mono hn x v)
  have upper := (scaled_mono hn hz w).trans_eq f
  have c := in_zone h hz lower.le upper.le
  obtain ⟨ls,len,win⟩ := (peak_spec hz n).2.2
  have t : bestAt n 2 z=peak z n := by
    rcases ranks c len win with cnt|cnt
    · exact (wins_iff hz).mp ⟨ls,len,win,cnt⟩
    exact j.trans ((wins_iff hz).mp ⟨ls,len,win,cnt⟩)
  have s := switch_of_tie c ((wins_iff hz).mpr t) ((wins_iff hz).mpr (j.symm.trans t))
  rw [s.value]
  exact ⟨s,c,lower,upper⟩

theorem segment (h : startN ≤ n) : Segment n 2 := by
  have u := first_segment (long h)
  refine ⟨u.1,fun r p q => ?_⟩
  rcases eq_or_lt_of_le q with rfl|g
  · exact (second h).1
  exact u.2 r p (by omega)

theorem critical (h : startN ≤ n) :
    Only n (probe n 2 2) 3 ∧ 2+sample (junction 2) n < travel n 2 := by
  obtain ⟨s,c,d,_⟩ := second h
  have hn : 2 ≤ n := (segment h).1
  obtain ⟨p,q⟩ := extra_unit c s
  rw [show advance 2=2 by norm_num [advance,slope]] at p
  have hz := s.pos.trans p
  have t := (sample_spec (junction_pos (by decide : 0 < 2)) hn).2
  have v : probe n 2 2 < sample (junction 2) n := by
    have := length_pos hn
    exact sub_lt_self _ (by positivity)
  have b := in_zone h hz (d.trans (scaled_mono hn s.pos p)).le
    ((scaled_mono hn hz v).trans_eq t).le
  refine ⟨fun ls len win => ?_,q⟩
  have a := s.after _ p _ len win
  have k := ranks b len win
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
