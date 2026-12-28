module
public import WordBases.GoldenFree

/-! Place the displaced zero blocks on either side of a freely marked interval. Strictly interior cuts are needed only in the two outside strips. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

variable {B : Strip m} {C : Strip n}

def shell (t : ℕ) (B : Strip m) (C : Strip n) : Strip (m+4+(n+n)+2+m+1) :=
  glue (glue (glue (glue (glue B (leftDuo t))
    (glue C (reverse (row t) C))) (reverse (row t) (rightDuo t)))
    (reflect (row t) B)) (lastBit (row t))

theorem separate {D : Strip m} {F : Strip n} (eq : shell t B C=shell t D F) :
    B=D ∧ C=F := by
  have a := glue_eq (glue_eq (glue_eq (glue_eq eq).1).1).1
  exact ⟨(glue_eq a.1).1,(glue_eq a.2).1⟩

theorem mid_span (h : Span (tip t) (tip t+free t) C) (hn : 0<n) :
    Span (start t) (row t-start t)
      (glue (glue (leftDuo t) (glue C (reverse (row t) C))) (reverse (row t) (rightDuo t))) := by
  have cap := (bounds t).2.2.2
  have pair := mirror h hn (mid t)
  have r := reversed (right_good t).1 (show tip t≤row t+1 by omega)
  rw [show row t+1-(start t+1)=row t-start t by omega] at r
  exact ((left_good t).1.glue pair (by decide) (by omega)).glue r (by omega) (by decide)

theorem shell_span (h : Span 0 (start t) B) (strict : ∀ i, (B i).lo<(B i).cut)
    (g : Span (tip t) (tip t+free t) C) (hm : 0<m) (hn : 0<n) :
    Span 0 (row t+1) (shell t B C) := by
  obtain ⟨_,lo,_,cap⟩ := bounds t
  have u := h.glue (left_good t).1 hm (by decide)
  have p := u.glue (mirror g hn (mid t)) (by omega) (by omega)
  have r := reversed (right_good t).1 (show tip t≤row t+1 by omega)
  rw [show row t+1-(start t+1)=row t-start t by omega] at r
  have rr := h.reflect (show start t≤row t by omega) strict
  exact ((p.glue r (by omega) (by decide)).glue rr (by omega) hm).glue (last_span _) (by omega) (by decide)

theorem shell_pos (h : Span 0 (start t) B) (strict : ∀ i, (B i).lo<(B i).cut)
    (g : Span (tip t) (tip t+free t) C) (hn : 0<n) (i) :
    0<((shell t B C) i).cut := by
  obtain ⟨a,lo,_,cap⟩ := bounds t
  have z := glue_pos (A:=B) (fun i => (Nat.zero_le _).trans_lt (strict i))
    (positive (left_good t).1 (by omega))
  have z' := glue_pos z (positive (mirror g hn (mid t)) (by omega))
  have r := reversed (right_good t).1 (show tip t≤row t+1 by omega)
  have z'' := glue_pos z' (positive r (by omega))
  have zz := glue_pos z'' (h.reflect_pos (show start t≤row t by omega))
  exact glue_pos zz (B:=lastBit (row t)) (fun _ => (show 0<row t by omega)) i

theorem shell_tally (h : Span 0 (start t) B) (g : Span (tip t) (tip t+free t) C) :
    tally (row t) (shell t B C)= -1 := by
  obtain ⟨_,lo,_,cap⟩ := bounds t
  have m := mid t
  have odd := odd_row t
  have e : tally (row t) (lastBit (row t))= -1 := by
    simp [tally,lastBit,alt,odd.neg_one_pow]
  rw [shell,tally_glue,tally_glue,tally_glue,tally_glue,tally_glue,
    (left_good t).2,opposite g (by omega) odd,
    negate (right_good t).1 (by omega) odd,(right_good t).2,h.cancel (by omega) odd,e]
  ring

theorem shell_key (h : Span 0 (start t) B) (strict : ∀ i, (B i).lo<(B i).cut)
    (g : Span (tip t) (tip t+free t) C) (hm : 0<m) (hn : 0<n)
    (dim : q+(m+4+(n+n)+2+m+1)=row t) :
    asPair (shell t B C) ∈ keys q (m+4+(n+n)+2+m) := by
  have a := shell_span h strict g hm hn
  have z := shell_tally h g
  refine Span.key (by rw [dim];exact a) (shell_pos h strict g hn) ?_
  rw [dim,z];rfl

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
