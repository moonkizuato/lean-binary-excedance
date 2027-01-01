module
public import WordBases.FoldGrowingWinners

/-! In the polynomial regime two consecutive winning ranks give a global switch. The larger comparison weight has no upper bound. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Light.monotone_support {vs : List ℕ} (h : Light n z) (hn : 2 ≤ n)
    (p : z < y) (l : ls.length=n) (v : vs.length=n)
    (e : mass z ls = peak z n) (f : mass y vs = peak y n) :
    occupied ls ≤ occupied vs := by
  have hz := h.pos
  have hy := hz.trans p
  have a := winner_min hy hn v f
  by_contra! bad
  have b := Light.half_defect h hn l e (by omega)
  have u := less_at_larger hz p bad (((peak_spec hz n).2.1 vs v).trans e.ge) b
  exact u.not_ge (((peak_spec hy n).2.1 ls l).trans f.ge)

theorem Light.support_between (h : Light n y) (hn : 2 ≤ n) (hx : 0 < x)
    (u : x < z) (v : z < y) (l : Wins n x r) (a : Wins n y (r+1))
    (g : ls.length=n) (e : mass z ls=peak z n) :
    occupied ls=r+1 ∨ occupied ls=r+2 := by
  obtain ⟨f,j,p,t⟩ := l
  obtain ⟨w,d,q,m⟩ := a
  have c := Light.monotone_support (h.down hn hx (u.trans v).le) hn u j g p e
  have b := Light.monotone_support (h.down hn (hx.trans u) v.le) hn v g d e q
  omega

theorem Light.make_switch (h : Light n z) (hn : 2 ≤ n)
    (l : Wins n z r) (a : Wins n z (r+1))
    (c : ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n →
      occupied ls=r+1 ∨ occupied ls=r+2) : Switch n r z := by
  refine ⟨h.pos,l,a,c,?_,?_⟩
  · intro x hx p ls g e
    obtain ⟨f,j,w,t⟩ := l
    exact (Light.monotone_support (h.down hn hx p.le) hn p g j e w).trans t.le
  intro y p ls g e
  obtain ⟨f,j,w,t⟩ := a
  exact t.ge.trans (Light.monotone_support h hn p j g w e)

theorem Light.switch_between (h : Light n y) (hn : 2 ≤ n) (hx : 0 < x) (p : x < y)
    (l : Only n x r) (u : Only n y (r+1)) :
    ∃ z : ℝ, x < z ∧ z < y ∧ Switch n r z := by
  have hy := h.pos
  have f := l.wins hx
  have g := u.wins hy
  have a : bestAt n (r+1) x < bestAt n r x := by
    rw [(wins_iff hx).mp f]
    refine lt_of_le_of_ne (bestAt_le hx n _) (fun e => ?_)
    have := l.unique ((wins_iff hx).mpr e)
    omega
  have b : bestAt n r y < bestAt n (r+1) y := by
    rw [(wins_iff hy).mp g]
    refine lt_of_le_of_ne (bestAt_le hy n _) (fun e => ?_)
    have := u.unique ((wins_iff hy).mpr e)
    omega
  obtain ⟨z,q,w,e⟩ := intermediate (f.nonempty hx) (g.nonempty hy) hx p
    (by linarith only [h.low,h.pos]) a b
  have small := h.down hn (hx.trans q) w.le
  have t (ls : List ℕ) := Light.support_between h hn hx q w f g (ls:=ls)
  obtain ⟨ls,d,m⟩ := (peak_spec small.pos n).2.2
  have v : bestAt n r z=peak z n := by
    rcases t ls d m with count|count
    · exact (wins_iff small.pos).mp ⟨ls,d,m,count⟩
    exact e.trans ((wins_iff small.pos).mp ⟨ls,d,m,count⟩)
  exact ⟨z,q,w,Light.make_switch small hn ((wins_iff small.pos).mpr v)
    ((wins_iff small.pos).mpr (e.symm.trans v)) t⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
