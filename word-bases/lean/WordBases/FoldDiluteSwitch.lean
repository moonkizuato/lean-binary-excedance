module
public import WordBases.FoldDilutePolynomials

/-! A global support threshold from two weights with the desired consecutive support counts. Larger weights are unrestricted. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

structure Switch (n r : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  left : Wins n z r
  right : Wins n z (r+1)
  atWeight : ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n →
    occupied ls=r+1 ∨ occupied ls=r+2
  before : ∀ x : ℝ, 0 < x → x < z → ∀ ls : List ℕ, ls.length=n → mass x ls=peak x n →
    occupied ls ≤ r+1
  after : ∀ y : ℝ, z < y → ∀ ls : List ℕ, ls.length=n → mass y ls=peak y n →
    r+2 ≤ occupied ls

theorem Switch.unique (p : Switch n r x) (hy : 0 < y)
    (a : Wins n y r) (b : Wins n y (r+1)) : y=x := by
  rcases lt_trichotomy y x with e|e|e
  · obtain ⟨ls,g,f,v⟩ := b
    have := p.before _ hy e _ g f
    omega
  · exact e
  obtain ⟨ls,g,f,v⟩ := a
  have := p.after _ e _ g f
  omega

theorem Switch.next (p : Switch n r x) (q : Switch n k y) (g : r < k) : x < y := by
  obtain ⟨ls,a,b,e⟩ := q.right
  rcases lt_trichotomy y x with u|u|u
  · have := p.before _ q.pos u _ a b
    omega
  · subst y
    have := p.atWeight _ a b
    omega
  exact u

theorem support_between (h : Small B n y) (hn : 2 ≤ n) (hx : 0 < x)
    (u : x < z) (v : z < y) (l : Wins n x r) (a : Wins n y (r+1))
    (g : ls.length=n) (e : mass z ls=peak z n) :
    occupied ls=r+1 ∨ occupied ls=r+2 := by
  obtain ⟨f,j,p,t⟩ := l
  obtain ⟨w,d,q,m⟩ := a
  have c := monotone_support (h.down hx (u.trans v).le) hn u j g p e
  have b := monotone_support (h.down (hx.trans u) v.le) hn v g d e q
  omega

theorem make_switch (h : Small B n z) (hn : 2 ≤ n)
    (l : Wins n z r) (a : Wins n z (r+1))
    (c : ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n →
      occupied ls=r+1 ∨ occupied ls=r+2) : Switch n r z := by
  refine ⟨h.pos,l,a,c,?_,?_⟩
  · intro x hx p ls g e
    obtain ⟨f,j,w,t⟩ := l
    exact (monotone_support (h.down hx p.le) hn p g j e w).trans t.le
  intro y p ls g e
  obtain ⟨f,j,w,t⟩ := a
  exact t.ge.trans (monotone_support h hn p j g w e)

theorem switch_between (h : Small B n y) (hn : 2 ≤ n) (hx : 0 < x) (p : x < y)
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
    (by linarith only [h.low]) a b
  have small := h.down (hx.trans q) w.le
  have t (ls : List ℕ) := support_between h hn hx q w f g (ls:=ls)
  obtain ⟨ls,d,m⟩ := (peak_spec small.pos n).2.2
  have v : bestAt n r z=peak z n := by
    rcases t ls d m with count|count
    · exact (wins_iff small.pos).mp ⟨ls,d,m,count⟩
    exact e.trans ((wins_iff small.pos).mp ⟨ls,d,m,count⟩)
  exact ⟨z,q,w,make_switch small hn ((wins_iff small.pos).mpr v)
    ((wins_iff small.pos).mpr (e.symm.trans v)) t⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
