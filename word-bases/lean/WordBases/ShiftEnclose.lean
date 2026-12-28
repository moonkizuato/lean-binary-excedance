module
public import WordBases.ShiftAdjacent

/-! Enclose any zero-score strip in mirrored cells, then append a singleton. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

structure Center (N a : ℕ) (C : Strip k) : Prop where
  span : Span a (N-a) C
  positive : ∀ i, 0<(C i).cut
  zero : tally N C=0

def enclose (N : ℕ) (A : Strip n) (C : Strip k) : Strip (n+k+n) :=
  glue (glue A C) (reflect N A)

def closeAt (N : ℕ) (C : Strip k) := glue C (lastBit N)

variable {A B : Strip n} {C D : Strip k}

theorem Center.outside (h : Center N a C) (pos : 0<k) (odd : Odd N)
    (hn : 0<n) (left : Span 0 a A) (inner : ∀ i, (A i).lo<(A i).cut) :
    Center N 0 (enclose N A C) := by
  have b : a≤N := by
    have z := h.span.range ⟨0,pos⟩
    omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.sub_zero]
    exact (left.glue h.span hn pos).glue (left.reflect b inner) (by omega) hn
  · have pp : ∀ i, 0<(A i).cut := fun i => Nat.zero_lt_of_lt (inner i)
    exact glue_pos (glue_pos pp h.positive) (left.reflect_pos b)
  rw [enclose,tally_glue,tally_glue,h.zero,left.cancel b odd,add_zero,add_neg_cancel]

theorem Center.closed (h : Center N 0 C) (pos : 0<k) :
    Span 0 (N+1) (closeAt N C) := by
  have a := h.span
  rw [Nat.sub_zero] at a
  exact a.glue (last_span N) pos (by decide)

theorem Center.hit (h : Center N 0 C) (pos : 0<k) (odd : Odd N) (size : q+(k+1)=N) :
    asPair (closeAt N C) ∈ keys q k := by
  apply Span.key
  · rw [size]
    exact h.closed pos
  · exact glue_pos h.positive (fun _ => odd.pos)
  rw [size,closeAt,tally_glue,h.zero]
  simp [tally,lastBit,alt,odd.neg_one_pow]

theorem Center.read (h : Center N 0 C) (g : Center N 0 D) (pos : 0<k)
    (e : asPair (closeAt N C)=asPair (closeAt N D)) : C=D :=
  (glue_eq ((h.closed pos).asPair_inj (g.closed pos) e)).1

theorem enclose_read (h : enclose N A C=enclose N B D) : A=B ∧ C=D :=
  glue_eq (glue_eq h).1

theorem count_by {α : Type} {U : Set α} (f : α → Strip k)
    (h : ∀ v ∈ U, Center N 0 (f v)) (inj : Set.InjOn f U)
    (pos : 0<k) (odd : Odd N) (size : q+(k+1)=N) :
    U.ncard ≤ (added 0 q k).ncard := by
  rw [first_count]
  apply Set.ncard_le_ncard_of_injOn (fun v => asPair (closeAt N (f v)))
    (fun v hv => (h v hv).hit pos odd size) _ (finite_keys _ _)
  intro u hu v hv e
  exact inj hu hv ((h u hu).read (h v hv) pos e)

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
