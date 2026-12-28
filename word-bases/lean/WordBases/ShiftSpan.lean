module
public import WordBases.ShiftCount

/-! Weighted intervals with matching endpoints. Concatenation preserves
validity and adds scores. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}


@[ext] structure Cell where
  lo : ℕ
  cut : ℕ
  hi : ℕ

abbrev Strip (r : ℕ) := Fin r → Cell

variable {l r z N : ℕ} {A : Strip n} {B : Strip m}

structure Span (l r : ℕ) (A : Strip n) : Prop where
  range : ∀ i, l ≤ (A i).lo ∧ (A i).lo ≤ (A i).cut ∧ (A i).cut < (A i).hi ∧ (A i).hi ≤ r
  left : ∀ i, i.val=0 → (A i).lo=l
  right : ∀ i, i.val+1=n → (A i).hi=r
  next : ∀ i j, i.val+1=j.val → (A i).hi=(A j).lo

def tally (N : ℕ) (A : Strip n) : ℤ :=
  ∑ i, (((A i).hi-(A i).lo:ℕ):ℤ)*alt N (A i).cut

def glue (A : Strip n) (B : Strip m) : Strip (n+m) := Fin.append A B

theorem tally_glue (N : ℕ) (A : Strip n) (B : Strip m) :
    tally N (glue A B)=tally N A+tally N B := by
  unfold tally glue
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem glue_eq {A' : Strip n} {B' : Strip m} (h : glue A B=glue A' B') :
    A=A' ∧ B=B' := by
  constructor
  · funext i;simpa [glue] using congrFun h (i.castAdd m)
  funext i;simpa [glue] using congrFun h (Fin.natAdd n i)

theorem Span.glue (a : Span l r A) (b : Span r z B) (pa : 0<n) (pb : 0<m) :
    Span l z (Shift.glue A B) := by
  have lr : l≤r := by have := a.range ⟨0,pa⟩;omega
  have rz : r≤z := by have := b.range ⟨0,pb⟩;omega
  unfold Shift.glue
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left];have := a.range i;omega
    | right i => rw [Fin.append_right];have := b.range i;omega
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left];exact a.left i
    | right i => simp only [Fin.val_natAdd];omega
  · intro i
    cases i using Fin.addCases with
    | left i => simp only [Fin.val_castAdd];omega
    | right i => simp only [Fin.val_natAdd,Fin.append_right];intro h;exact b.right i (by omega)
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.append_left,Fin.append_right] <;> intro h
  · exact a.next _ _ h
  · rename_i i j
    rw [a.right i (by omega),b.left j (by omega)]
  · omega
  exact b.next _ _ (by omega)

theorem glue_pos (a : ∀ i, 0<(A i).cut) (b : ∀ i, 0<(B i).cut) (i) :
    0<((glue A B) i).cut := by
  cases i using Fin.addCases <;> simp [glue,a,b]

def asPair (A : Strip (k+1)) : Pair k := (fun i => (A i).cut,fun i => (A i).hi)

variable {D E : Strip (k+1)}

theorem Span.start (h : Span 0 N D) (i) : prev (asPair D).2 i=(D i).lo := by
  cases i using Fin.cases with
  | zero => simp [prev];exact (h.left _ rfl).symm
  | succ i =>
    simp only [prev,Fin.cons_succ,asPair]
    exact h.next _ _ rfl

theorem Span.asPair_inj (h : Span 0 N D) (g : Span 0 N E) (e : asPair D=asPair E) : D=E := by
  funext i
  have a : (D i).lo=(E i).lo := by rw [← h.start,← g.start,e]
  have b := congrArg (fun p : Pair k => p.1 i) e
  have c := congrArg (fun p : Pair k => p.2 i) e
  simp only [asPair] at b c
  exact Cell.ext a b c

theorem Span.key (h : Span 0 (q+(k+1)+1) D) (p : ∀ i, 0<(D i).cut)
    (u : (tally (q+(k+1)) D).natAbs=1) : asPair D ∈ keys q k := by
  have hy : StrictMono (asPair D).2 := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change (D i.castSucc).hi<(D i.succ).hi
    rw [h.next i.castSucc i.succ rfl]
    have := h.range i.succ
    omega
  constructor
  · refine ⟨p,fun i => (h.range i).2.2.1,fun i => (h.range i).2.2.2,?_⟩
    intro i j lt
    have z := separated hy lt
    rw [h.start] at z
    exact z.trans (h.range j).2.1
  simp only [score,lengthAt,h.start]
  exact u

end WordBases.Pieces.WindowPoly.Path.Shift
