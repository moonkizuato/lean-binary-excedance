module
public import WordBases.ShiftSpan

/-! For odd width, reflection negates the score. A cut strictly inside
each original gap ensures that the reflected half-open gap contains it. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}


variable {N r : ℕ} {A : Strip n}

theorem reflected_alt (odd : Odd N) (h : a≤N) : alt N (N-a)= -alt N a := by
  have o : (-1:ℤ)^N= -1 := odd.neg_one_pow
  have e : (-1:ℤ)^(N-a)= -((-1:ℤ)^a) := by
    calc
      _ = (-1:ℤ)^(N-a)*((-1:ℤ)^a*(-1:ℤ)^a) := by rw [← mul_pow];simp
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h,o,neg_one_mul]
  rw [alt,alt,e,Nat.choose_symm h,neg_mul]

def reflect (N : ℕ) (A : Strip n) : Strip n := fun i =>
  ⟨N-(A i.rev).hi,N-(A i.rev).cut,N-(A i.rev).lo⟩

theorem Span.reflect (h : Span 0 r A) (b : r≤N) (p : ∀ i, (A i).lo<(A i).cut) :
    Span (N-r) N (Shift.reflect N A) := by
  unfold Shift.reflect
  constructor
  · intro i
    have := h.range i.rev
    have := p i.rev
    dsimp
    omega
  · intro i z
    rw [h.right i.rev (by rw [Fin.val_rev];omega)]
  · intro i z
    rw [h.left i.rev (by rw [Fin.val_rev];omega),Nat.sub_zero]
  intro i j e
  rw [h.next j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev];omega)]

theorem Span.reflect_pos (h : Span 0 r A) (b : r≤N) (i) :
    0<((Shift.reflect N A) i).cut := by
  have := h.range i.rev
  simp only [Shift.reflect]
  omega

theorem Span.cancel (h : Span 0 r A) (b : r≤N) (odd : Odd N) :
    tally N (Shift.reflect N A)= -tally N A := by
  unfold tally
  rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm (n:=n))]
  apply sum_congr rfl
  intro i _
  simp only [Shift.reflect,Fin.revPerm_apply]
  have v := h.range i.rev
  rw [show N-(A i.rev).lo-(N-(A i.rev).hi)=(A i.rev).hi-(A i.rev).lo by omega,
    reflected_alt odd (by omega),mul_neg]

end WordBases.Pieces.WindowPoly.Path.Shift
