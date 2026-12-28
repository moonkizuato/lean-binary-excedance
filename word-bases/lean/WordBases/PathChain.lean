module
public import WordBases.PathLevel

/-! Delete the gap of prescribed length. The surviving cuts and endpoints
form a chain with alternating strict and weak inequalities. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

structure Chain (L M : ℕ) (x b : Fin k → ℕ) : Prop where
  low : ∀ i, L ≤ x i
  sep : ∀ i, x i < b i
  high : ∀ i, b i ≤ M
  next : ∀ i j, i < j → b i ≤ x j

def floorAt (r : Fin (k+1)) := if r=0 then 0 else 1

def move (r : Fin (k+1)) (a : ℕ) (i : Fin k) := if i.castSucc < r then 0 else a

def before (b : Fin k → ℕ) (r : Fin (k+1)) := (Fin.cons 0 b : Fin (k+1) → ℕ) r

theorem Chain.before_high (h : Chain L M x b) (r) : before b r ≤ M := by
  cases r using Fin.cases with
  | zero => simp [before]
  | succ i => simpa [before] using h.high i

theorem Chain.before_left (h : Chain L M x b) {i : Fin k} (e : i.castSucc<r) :
    b i ≤ before b r := by
  cases r using Fin.cases with
  | zero => simp at e
  | succ j =>
    simp only [before,Fin.cons_succ]
    rcases (show i≤j by simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at *; omega).eq_or_lt with eq|lt
    · rw [eq]
    exact (h.next _ _ lt).trans (h.sep j).le

theorem Chain.before_right (h : Chain L M x b) {i : Fin k} (e : r ≤ i.castSucc) :
    before b r ≤ x i := by
  cases r using Fin.cases with
  | zero => simp [before]
  | succ j =>
    simp only [before,Fin.cons_succ]
    exact h.next _ _ (by simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at *; omega)

theorem move_mono (r : Fin (k+1)) (a : ℕ) : Monotone (move r a) := by
  intro i j e
  unfold move
  split_ifs <;> simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc] at * <;> omega

theorem move_lt {i : Fin k} (h : r.succAbove i<r) : move r a i=0 :=
  ite_eq_left ((Fin.succAbove_lt_iff r i).mp h)

theorem move_gt {i : Fin k} (h : r<r.succAbove i) : move r a i=a :=
  ite_eq_right (fun p => h.not_ge ((Fin.succAbove_lt_iff r i).mpr p).le)

theorem prev_iff {y : Fin (k+1) → ℕ} (hy : StrictMono y) {i : Fin (k+1)} {u : ℕ} :
    prev y i ≤ u ↔ ∀ j, j < i → y j ≤ u := by
  cases i using Fin.cases with
  | zero => simp [prev]
  | succ l =>
    simp only [prev,Fin.cons_succ]
    exact ⟨fun e j hj => (hy.monotone (show j≤l.castSucc by simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at *; omega)).trans e,
      fun e => e _ (Fin.castSucc_lt_succ (i:=l))⟩

def ends (r : Fin (k+1)) (a : ℕ) (b : Fin k → ℕ) : Fin (k+1) → ℕ :=
  Fin.insertNth (α:=fun _ => ℕ) r (before b r+a) (fun i => b i+move r a i)

def cuts (r : Fin (k+1)) (a : ℕ) (x : Fin k → ℕ) (i : Fin k) := x i+move r a i

theorem ends_gap (r : Fin (k+1)) (a : ℕ) (b : Fin k → ℕ) :
    ends r a b r=before b r+a := Fin.insertNth_apply_same _ _ _

theorem ends_other (r : Fin (k+1)) (a : ℕ) (b : Fin k → ℕ) (i) :
    ends r a b (r.succAbove i)=b i+move r a i := Fin.insertNth_apply_succAbove _ _ _ _

theorem ends_prev (r : Fin (k+1)) (a : ℕ) (b : Fin k → ℕ) :
    prev (ends r a b) r=before b r := by
  cases r using Fin.cases with
  | zero => simp [prev,before]
  | succ i =>
    have lt := Fin.castSucc_lt_succ (i:=i)
    have e := ends_other i.succ a b i
    rw [Fin.succAbove_of_castSucc_lt _ _ lt,move,ite_eq_left lt,add_zero] at e
    simpa [prev,before] using e

theorem ends_length (r : Fin (k+1)) (a : ℕ) (b : Fin k → ℕ) :
    lengthAt (ends r a b) r=a := by
  rw [lengthAt,ends_gap,ends_prev,Nat.add_sub_cancel_left]

end WordBases.Pieces.WindowPoly.Path
