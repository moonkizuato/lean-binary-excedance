module
public import WordBases.PathShrink

/-! A strictly increasing tuple of 2k integers specifies the k remaining
cut and endpoint pairs. The bounds use all available space on both sides. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

def evenSlot (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
def oddSlot (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩

theorem slots (i : Fin (2*k)) : ∃ j, i=evenSlot j ∨ i=oddSlot j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [Fin.ext_iff,evenSlot,oddSlot]
  omega

theorem tail_bound {f : Fin n → ℕ} (h : StrictMono f) (b : ∀ i, f i < M) (i) :
    f i+n ≤ M+i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.reverseInduction with
    | last =>
      have := b (Fin.last n)
      rw [Fin.val_last]
      omega
    | cast i ih =>
      have := h (Fin.castSucc_lt_succ (i:=i))
      rw [Fin.val_succ] at ih
      rw [Fin.val_castSucc]
      omega

def firsts (L : ℕ) (f : Fin (2*k) → ℕ) (i : Fin k) := f (evenSlot i)-i.val+L

def lasts (L : ℕ) (f : Fin (2*k) → ℕ) (i : Fin k) := f (oddSlot i)-i.val+L

structure Sorted (M : ℕ) (f : Fin n → ℕ) : Prop where
  strict : StrictMono f
  bound : ∀ i, f i<M

variable {f : Fin (2*k) → ℕ}

theorem firsts_exact (L : ℕ) (h : StrictMono f) (i : Fin k) :
    firsts L f i+i.val-L=f (evenSlot i) := by
  have le := sorted_bound h (evenSlot i)
  change 2*i.val ≤ _ at le
  unfold firsts
  omega

theorem lasts_exact (L : ℕ) (h : StrictMono f) (i : Fin k) :
    lasts L f i+i.val-L=f (oddSlot i) := by
  have le := sorted_bound h (oddSlot i)
  change 2*i.val+1 ≤ _ at le
  unfold lasts
  omega

theorem mono_distance {f : Fin n → ℕ} (h : StrictMono f) {i j : Fin n} (e : i≤j) :
    f i + j.val ≤ f j + i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero =>
      have eq := le_antisymm e (Fin.zero_le _)
      rw [eq]
    | succ j ih =>
      rcases e.eq_or_lt with eq|lt
      · rw [eq]
      have le : i ≤ j.castSucc := by
        simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *
        omega
      have u := ih le
      have := h (Fin.castSucc_lt_succ (i:=j))
      rw [Fin.val_castSucc] at u
      rw [Fin.val_succ]
      omega

theorem Sorted.chain (h : Sorted (M+k-L) f) : Chain L M (firsts L f) (lasts L f) := by
  constructor
  · intro i
    unfold firsts
    omega
  · intro i
    have le := sorted_bound h.strict (evenSlot i)
    change 2*i.val ≤ _ at le
    have e := h.strict (show evenSlot i < oddSlot i from Nat.lt_succ_self _)
    unfold firsts lasts
    omega
  · intro i
    have e := tail_bound h.strict h.bound (oddSlot i)
    have le := sorted_bound h.strict (oddSlot i)
    change f (oddSlot i)+2*k ≤ M+k-L+(2*i.val+1) at e
    change 2*i.val+1 ≤ _ at le
    have := i.isLt
    unfold lasts
    omega
  intro i j ij
  have le := sorted_bound h.strict (oddSlot i)
  have u := sorted_bound h.strict (evenSlot j)
  have l : oddSlot i ≤ evenSlot j := by
    simp only [Fin.lt_def,Fin.le_def,oddSlot,evenSlot] at *
    omega
  have e := mono_distance h.strict l
  change 2*i.val+1 ≤ _ at le
  change 2*j.val ≤ _ at u
  change f (oddSlot i)+2*j.val ≤ f (evenSlot j)+(2*i.val+1) at e
  unfold lasts firsts
  change i.val<j.val at ij
  omega

end WordBases.Pieces.WindowPoly.Path
