module
public import WordBases.Ray5
public import WordBases.Ray6
public import WordBases.Ray7
public import WordBases.Ray8
public import WordBases.Ray9
public import WordBases.Ray10
public import WordBases.Ray11

/-! An inductive cover of single pieces. The small residual lists mean
only that the displayed certificates have not classified those profiles. -/
@[expose] public section
namespace WordBases
namespace Rays
open Multiplicity
variable {m : ℕ}

def single (b : Fin m → ℕ) : Prop :=
  b ∈ Profiles.allowed m ∧ ∀ i, i.val+1 < m → i.val < b i

private theorem reduced {b : Fin (m+1) → ℕ} (ok : single b) : single (drop b) := by
  refine ⟨⟨fun {_ _} le => Nat.sub_le_sub_right (ok.1.1 (Fin.succ_le_succ_iff.mpr le)) _,?_⟩,?_⟩
  · intro i
    have h := ok.1.2 i.succ
    rw [Fin.val_succ] at h
    simp only [drop]
    omega
  · intro i hi
    have h := ok.2 i.succ (by rw [Fin.val_succ]; omega)
    rw [Fin.val_succ] at h
    simp only [drop]
    omega

private def push (a : ℕ) (q : Fin m → ℕ) : Fin (m+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) a (fun i => q i + 1)

private def checkNext (small : List (Fin (m+1) → ℕ)) (next : List (Fin (m+2) → ℕ)) :=
  ∀ q ∈ small, ∀ a : Fin (q 0+1), ∃ r ∈ next, ∀ i, push (a.val+1) q i = r i

def remaining (small : List (Fin m → ℕ)) :=
  ∀ b, single b → b ∉ small → (fiber b).Infinite

private theorem step {small : List (Fin (m+1) → ℕ)} {marked next : List (Fin (m+2) → ℕ)}
    (before : remaining small)
    (cert : ∀ {b}, b ∈ marked → (fiber b).Infinite)
    (checked : checkNext small (marked ++ next)) : remaining next := by
  intro b ok avoid
  by_cases h : drop b ∈ small
  · have lo := ok.2 0 (by simp)
    change 0 < b 0 at lo
    have le : b 0 ≤ b (Fin.succ 0) := ok.1.1 (Fin.zero_le _)
    let a : Fin (drop b 0 + 1) := ⟨b 0-1,by simp only [drop]; omega⟩
    obtain ⟨r,hr,e⟩ := checked (drop b) h a
    have eq : b = r := by
      funext i
      rw [← e i]
      cases i using Fin.cases with
      | zero => simp only [push,Fin.cons_zero,a]; omega
      | succ j =>
        have hj := (ok.1.2 j.succ).1
        rw [Fin.val_succ] at hj
        simp only [push,Fin.cons_succ,drop]
        omega
    rw [← eq] at hr
    exact cert ((List.mem_append.mp hr).resolve_right avoid)
  · exact restore ok.1 (before _ (reduced ok) h)

def rest1 : List (Fin 1 → ℕ) := [![0]]

theorem classify1 : remaining rest1 := by
  intro b h avoid
  have e : b = ![0] := by
    funext i
    fin_cases i
    have t := (h.1.2 0).2
    change b 0 = 0
    omega
  exact (avoid (by simp [rest1,e])).elim

def rest2 : List (Fin 2 → ℕ) :=
  [ ![1,1] ]

theorem classify2 : remaining rest2 := by
  apply step (marked := []) classify1 (by simp)
  unfold checkNext
  decide +kernel

def rest3 : List (Fin 3 → ℕ) :=
  [ ![1,2,2],
    ![2,2,2] ]

theorem classify3 : remaining rest3 := by
  apply step (marked := []) classify2 (by simp)
  unfold checkNext
  decide +kernel

def rest4 : List (Fin 4 → ℕ) :=
  [ ![1,2,3,3],
    ![1,3,3,3],
    ![2,2,3,3],
    ![2,3,3,3],
    ![3,3,3,3] ]

theorem classify4 : remaining rest4 := by
  apply step (marked := []) classify3 (by simp)
  unfold checkNext
  decide +kernel

def rest5 : List (Fin 5 → ℕ) :=
  [ ![1,2,3,4,4],
    ![1,2,4,4,4],
    ![1,3,4,4,4],
    ![2,2,4,4,4],
    ![2,3,3,4,4],
    ![3,3,3,4,4] ]

theorem classify5 : remaining rest5 := by
  apply step classify4 covers5
  unfold checkNext
  decide +kernel

def rest6 : List (Fin 6 → ℕ) :=
  [ ![1,2,3,5,5,5],
    ![1,3,3,5,5,5],
    ![2,2,3,5,5,5],
    ![2,3,3,5,5,5],
    ![3,3,3,5,5,5] ]

theorem classify6 : remaining rest6 := by
  apply step classify5 covers6
  unfold checkNext
  decide +kernel

def rest7 : List (Fin 7 → ℕ) :=
  [ ![1,2,3,4,6,6,6],
    ![2,2,3,4,6,6,6],
    ![2,2,4,4,6,6,6] ]

theorem classify7 : remaining rest7 := by
  apply step classify6 covers7
  unfold checkNext
  decide +kernel

def rest8 : List (Fin 8 → ℕ) :=
  [ ![1,3,3,5,5,7,7,7],
    ![3,3,3,5,5,7,7,7] ]

theorem classify8 : remaining rest8 := by
  apply step classify7 covers8
  unfold checkNext
  decide +kernel

def rest9 : List (Fin 9 → ℕ) :=
  [ ![2,2,4,4,6,6,8,8,8] ]

theorem classify9 : remaining rest9 := by
  apply step classify8 covers9
  unfold checkNext
  decide +kernel

def rest10 : List (Fin 10 → ℕ) :=
  [ ![1,3,3,5,5,7,7,9,9,9],
    ![3,3,3,5,5,7,7,9,9,9] ]

theorem classify10 : remaining rest10 := by
  apply step classify9 covers10
  unfold checkNext
  decide +kernel

def rest11 : List (Fin 11 → ℕ) :=
  [ ![2,2,4,4,6,6,8,8,10,10,10] ]

theorem classify11 : remaining rest11 := by
  apply step classify10 covers11
  unfold checkNext
  decide +kernel

/-- A single piece of any size at least 11 is covered unless its last
11 weights are one explicit translated pattern. This is a necessary condition
for finiteness and does not assert finiteness for the exception. -/
theorem long {k : ℕ} {b : Fin (11+k) → ℕ} (ok : single b)
    (hne : endWeights (n:=11) k b ≠ ![2,2,4,4,6,6,8,8,10,10,10]) : (fiber b).Infinite := by
  induction k with
  | zero =>
    apply classify11 b ok
    simpa [rest11] using (show b ≠ ![2,2,4,4,6,6,8,8,10,10,10] from by
      intro h
      apply hne
      rw [← h]
      funext i
      simp [endWeights])
  | succ k ih =>
    apply restore ok.1
    apply ih (reduced ok)
    intro h
    apply hne
    rw [← h]
    funext i
    simp only [endWeights,drop,Nat.sub_sub]
    have e : (⟨k+i.val,by omega⟩ : Fin (11+k)).succ =
        (⟨k+1+i.val,by omega⟩ : Fin (11+(k+1))) := by
      apply Fin.ext
      rw [Fin.val_succ]
      dsimp only
      omega
    rw [e,add_comm 1 k]

end Rays
end WordBases
