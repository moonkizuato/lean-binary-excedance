module
public import WordBases.PathTail

/-! Split an alternating chain into its cumulative widths and cumulative
unused distances. This works for empty chains and for a zero first cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

def previous (p : Fin k → ℕ) (i : Fin k) := before p i.castSucc

def first (p : Fin k → ℕ) := if h : 0<k then p ⟨0,h⟩ else 0

def widths (x b : Fin k → ℕ) (i : Fin k) := ∑ j ∈ Iic i, (b j-x j)

def spaces (x b : Fin k → ℕ) (i : Fin k) := b i-widths x b i

def lower (p g : Fin k → ℕ) (i : Fin k) := previous p i + g i

def upperEnd (p g : Fin k → ℕ) (i : Fin k) := p i + g i

structure Distances (L M : ℕ) (p g : Fin k → ℕ) : Prop where
  pos : ∀ i, 0<p i
  strict : StrictMono p
  low : ∀ i, L≤g i
  mono : Monotone g
  cap : ∀ i, p i+g i≤M

theorem prev_zero (p : Fin (k+1) → ℕ) : previous p 0=0 := by
  rw [previous,Fin.castSucc_zero,before,Fin.cons_zero]

theorem prev_succ (p : Fin (k+1) → ℕ) (i : Fin k) :
    previous p i.succ=p i.castSucc := by
  rw [previous,show i.succ.castSucc=i.castSucc.succ by rfl,before,Fin.cons_succ]

theorem widths_sum (x b : Fin k → ℕ) (i) :
    widths x b i=previous (widths x b) i+(b i-x i) := by
  have eq : previous (widths x b) i=∑ j ∈ Iio i, (b j-x j) := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        have e : Iio (0 : Fin (k+1))=∅ := by ext j;simp
        rw [prev_zero,e,sum_empty]
      | succ i =>
        have e : Iio i.succ=Iic i.castSucc := by
          ext j
          simp only [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
          omega
        rw [prev_succ,e,widths]
  rw [eq,widths]
  exact (sum_Iio_add_eq_sum_Iic (f:=fun j => b j-x j) i).symm

theorem Chain.prev_le (h : Chain L M x b) (i) :
    previous (widths x b) i+L ≤ x i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => rw [prev_zero,zero_add];exact h.low _
    | succ j ih =>
      rw [prev_succ,widths_sum]
      have := h.next _ _ (Fin.castSucc_lt_succ (i:=j))
      have := h.sep j.castSucc
      omega

theorem Chain.distances (h : Chain L M x b) : Distances L M (widths x b) (spaces x b) := by
  constructor
  · intro i
    rw [widths_sum]
    have := h.sep i
    omega
  · cases k with
    | zero => exact fun i => Fin.elim0 i
    | succ k =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rw [widths_sum x b i.succ,prev_succ]
      have := h.sep i.succ
      omega
  · intro i
    rw [spaces,widths_sum]
    have := h.prev_le i
    have := h.sep i
    omega
  · cases k with
    | zero => exact fun i => Fin.elim0 i
    | succ k =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      rw [spaces,spaces,widths_sum x b i.succ,prev_succ]
      have := h.next _ _ (Fin.castSucc_lt_succ (i:=i))
      have := h.sep i.succ
      omega
  intro i
  rw [spaces]
  have := h.prev_le i
  have := h.sep i
  have := h.high i
  rw [widths_sum]
  omega

theorem Chain.recover (h : Chain L M x b) :
    lower (widths x b) (spaces x b)=x ∧ upperEnd (widths x b) (spaces x b)=b := by
  constructor <;> funext i <;> have a := h.prev_le i <;> have t := h.sep i
  · rw [lower,spaces,widths_sum]
    omega
  rw [upperEnd,spaces,widths_sum]
  omega

theorem Distances.chain (h : Distances L M p g) :
    Chain L M (lower p g) (upperEnd p g) := by
  constructor
  · intro i
    exact (h.low i).trans (Nat.le_add_left _ _)
  · intro i
    apply Nat.add_lt_add_right
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      cases i using Fin.cases with
      | zero => rw [prev_zero];exact h.pos _
      | succ i => rw [prev_succ];exact h.strict (Fin.castSucc_lt_succ (i:=i))
  · exact h.cap
  intro i j ij
  apply Nat.add_le_add _ (h.mono ij.le)
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i ij).elim
    | succ j =>
      rw [prev_succ]
      apply h.strict.monotone
      simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at *
      omega

theorem Distances.recover (h : Distances L M p g) :
    widths (lower p g) (upperEnd p g)=p ∧ spaces (lower p g) (upperEnd p g)=g := by
  have e : widths (lower p g) (upperEnd p g)=p := by
    funext i
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      induction i using Fin.induction with
      | zero =>
        rw [widths_sum,prev_zero,upperEnd,lower,prev_zero]
        omega
      | succ i ih =>
        rw [widths_sum,prev_succ,ih,upperEnd,lower,prev_succ]
        have := h.strict (Fin.castSucc_lt_succ (i:=i))
        omega
  exact ⟨e,funext fun i => by rw [spaces,e,upperEnd,Nat.add_sub_cancel_left]⟩

end WordBases.Pieces.WindowPoly.Path
