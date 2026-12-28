module
public import WordBases.LightCandidates

/-! Reflection of integer positions sends [a,b) to [N+1-b,N+1-a). A cut at a is allowed. For odd N the contributions cancel. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

def reverse (N : ℕ) (L : Strip n) : Strip n := fun i =>
  ⟨N+1-(L i.rev).hi,N-(L i.rev).cut,N+1-(L i.rev).lo⟩

theorem reversed {L : Strip n} (h : Span a b L) (cap : b≤N+1) :
    Span (N+1-b) (N+1-a) (reverse N L) := by
  unfold reverse
  constructor
  · intro i
    have := h.range i.rev
    dsimp
    omega
  · intro i eq
    rw [h.right i.rev (by rw [Fin.val_rev];omega)]
  · intro i eq
    rw [h.left i.rev (by rw [Fin.val_rev];omega)]
  intro i j eq
  rw [h.next j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev];omega)]

theorem negate {L : Strip n} (h : Span a b L) (cap : b≤N+1) (odd : Odd N) :
    tally N (reverse N L)= -tally N L := by
  unfold tally
  rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm (n:=n))]
  apply sum_congr rfl
  intro i _
  simp only [reverse,Fin.revPerm_apply]
  have z := h.range i.rev
  rw [show N+1-(L i.rev).lo-(N+1-(L i.rev).hi)=(L i.rev).hi-(L i.rev).lo by omega,
    reflected_alt odd (by omega),mul_neg]

theorem mirror {L : Strip n} (h : Span E (E+U) L) (hn : 0<n)
    (m : N+1=2*(E+U)) :
    Span E (N+1-E) (glue L (reverse N L)) := by
  have t := reversed h (show E+U≤N+1 by omega)
  rw [show N+1-(E+U)=E+U by omega] at t
  exact h.glue t hn hn

theorem opposite {L : Strip n} (h : Span a b L) (cap : b≤N+1) (odd : Odd N) :
    tally N (glue L (reverse N L))=0 := by
  rw [tally_glue,negate h cap odd,add_neg_cancel]

theorem positive {L : Strip n} (h : Span a b L) (pos : 0<a) (i) : 0<(L i).cut :=
  pos.trans_le ((h.range i).1.trans (h.range i).2.1)

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
