module
public import WordBases.ShiftFrame

/-! Selecting 2d+1 interior marks creates d+1 intervals with strictly
interior cuts. Reading alternating entries recovers the selected marks. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {d i j : ℕ} {f g : Fin (2*d+1) → ℕ}

def mark (a : ℕ) (f : Fin (2*d+1) → ℕ) (i : ℕ) :=
  if z : 0 < i ∧ i ≤ 2*d+1 then f ⟨i-1,by omega⟩+1 else if i=0 then 0 else a

def outer (a : ℕ) (f : Fin (2*d+1) → ℕ) : Strip (d+1) :=
  fun i => ⟨mark a f (2*i.val),mark a f (2*i.val+1),mark a f (2*i.val+2)⟩

theorem mark_start (a : ℕ) (f : Fin (2*d+1) → ℕ) : mark a f 0=0 := by simp [mark]

theorem mark_end (a : ℕ) (f : Fin (2*d+1) → ℕ) : mark a f (2*d+2)=a := by simp [mark]

theorem mark_read (a : ℕ) (f : Fin (2*d+1) → ℕ) (i) : mark a f (i.val+1)=f i+1 := by
  simp [mark,show i.val+1≤2*d+1 from i.isLt]

theorem mark_mono (ha : 0<a) (h : Sorted (a-1) f) (l : i<j) (r : j≤2*d+2) :
    mark a f i<mark a f j := by
  unfold mark
  split
  · rename_i hi
    split
    · rename_i hj
      exact Nat.succ_lt_succ (h.strict (show (⟨i-1,by omega⟩ : Fin (2*d+1)) <
        ⟨j-1,by omega⟩ by rw [Fin.lt_def];dsimp;omega))
    have z := h.bound ⟨i-1,by omega⟩
    split <;> omega
  split_ifs <;> omega

theorem outer_span (ha : 0<a) (h : Sorted (a-1) f) : Span 0 a (outer a f) := by
  constructor
  · intro i
    refine ⟨Nat.zero_le _,(mark_mono ha h (Nat.lt_succ_self (2*i.val)) (by omega)).le,
      mark_mono ha h (Nat.lt_succ_self (2*i.val+1)) (by omega),?_⟩
    change mark a f (2*i.val+2)≤a
    rcases lt_or_eq_of_le (show 2*i.val+2≤2*d+2 by omega) with lt|eq
    · have := mark_mono ha h lt le_rfl
      rw [mark_end] at this;omega
    rw [eq,mark_end]
  · intro i z
    simp [outer,z,mark_start]
  · intro i z
    simp only [outer,show i.val=d by omega,mark_end]
  intro i j e
  simp only [outer,show 2*i.val+2=2*j.val by omega]

theorem outer_inner (ha : 0<a) (h : Sorted (a-1) f) (i) :
    (outer a f i).lo < (outer a f i).cut :=
  mark_mono ha h (Nat.lt_succ_self (2*i.val)) (by omega)

theorem outer_inj (e : outer a f=outer a g) : f=g := by
  funext i
  let l : Fin (d+1) := ⟨(i.val+1)/2,by omega⟩
  have eq : mark a f (i.val+1)=mark a g (i.val+1) := by
    rcases (show i.val+1=2*l.val ∨ i.val+1=2*l.val+1 by unfold l;dsimp;omega) with v|v
    · rw [v];exact congrArg Cell.lo (congrFun e l)
    rw [v];exact congrArg Cell.cut (congrFun e l)
  rwa [mark_read,mark_read,Nat.add_right_cancel_iff] at eq

end WordBases.Pieces.WindowPoly.Path.Shift
