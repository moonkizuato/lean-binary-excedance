module
public import WordBases.ShiftCore

/-! Assemble the mirror family, followed by the final singleton. The
word-set key retains both the initial strip and the middle parameter. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {p r u v : ℕ} {A B : Strip n}

def lastBit (N : ℕ) : Strip 1 := fun _ => ⟨N,N,N+1⟩

def frame (a p r u : ℕ) (A : Strip n) : Strip (n+4+n+1) :=
  glue (glue (glue A (core a p r u)) (reflect (width a p r) A)) (lastBit (width a p r))

theorem frame_inj (e : frame a p r u A=frame a p r v B) : A=B ∧ u=v := by
  have g := glue_eq (glue_eq (glue_eq e).1).1
  have h : a+2*p+1+u=a+2*p+1+v := congrArg (fun C : Strip 4 => (C 2).cut) g.2
  exact ⟨g.1,Nat.add_left_cancel h⟩

theorem last_span (N : ℕ) : Span N (N+1) (lastBit N) := by
  constructor
  · simp [lastBit]
  · intro i _;rfl
  · intro i _;rfl
  intro i j e
  omega

theorem frame_span (hp : 0<p) (hu : u<r-2*p) (hn : 0<n) (a0 : Span 0 a A)
    (inner : ∀ i, (A i).lo<(A i).cut) :
    Span 0 (width a p r+1) (frame a p r u A) := by
  have z := a0.glue (core_span a hp hu) hn (by decide)
  have b := a0.reflect (show a≤width a p r by unfold width;omega) inner
  exact (z.glue b (by omega) hn).glue (last_span _) (by omega) (by decide)

theorem frame_positive (hp : 0<p) (hu : u<r-2*p) (ha : 0<a) (a0 : Span 0 a A)
    (inner : ∀ i, (A i).lo<(A i).cut) (i) : 0<(frame a p r u A i).cut := by
  have g (j) : 0<(A j).cut := Nat.zero_lt_of_lt (inner j)
  have l (j) : 0<(core a p r u j).cut := by
    have := (core_span a hp hu).range j
    omega
  have t := a0.reflect_pos (show a≤width a p r by unfold width;omega)
  have x (j) : 0<(lastBit (width a p r) j).cut := Nat.succ_pos _
  exact glue_pos (glue_pos (glue_pos g l) t) x i

theorem frame_tally (hp : 0<p) (hu : u<r-2*p) (h : a+p+1=2*p*r) (a0 : Span 0 a A) :
    tally (width a p r) (frame a p r u A)= -1 := by
  have o := width_odd a p r
  rw [frame,tally_glue,tally_glue,tally_glue,core_zero hp hu h,
    a0.cancel (by unfold width;omega) o,add_zero,add_neg_cancel,zero_add]
  simp [tally,lastBit,alt,o.neg_one_pow]

theorem frame_key (hp : 0<p) (hu : u<r-2*p) (hn : 0<n) (ha : 0<a) (h : a+p+1=2*p*r)
    (dim : q+(n+4+n+1)=width a p r) (a0 : Span 0 a A) (inner : ∀ i, (A i).lo<(A i).cut) :
    asPair (frame a p r u A) ∈ keys q (n+4+n) := by
  apply Span.key _ (frame_positive hp hu ha a0 inner)
  · rw [dim,frame_tally hp hu h a0];decide
  rw [dim]
  exact frame_span hp hu hn a0 inner

end WordBases.Pieces.WindowPoly.Path.Shift
