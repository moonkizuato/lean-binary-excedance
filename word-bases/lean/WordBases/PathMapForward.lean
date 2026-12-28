module
public import WordBases.PathMaps

/-! Build a partial contraction from the two cumulative lists. The omitted
gap index is its number of strictly right-moving points. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

def bonus (r : Fin (k+1)) (c : ℕ) (i : Fin k) := if i.castSucc < r then c else 0

def inputs (r : Fin (k+1)) (p g : Fin k → ℕ) (i : Fin k) :=
  p i+g i-bonus r (first g) i

def outputs (r : Fin (k+1)) (p g : Fin k → ℕ) (i : Fin k) :=
  p i+before g r

theorem bonus_anti (r : Fin (k+1)) (c : ℕ) : Antitone (bonus r c) := by
  intro i j ij
  have lt : i.castSucc ≤ j.castSucc := by simpa
  unfold bonus
  split_ifs <;> omega

theorem Distances.bonus_le (h : Distances L M p g) (r : Fin (k+1)) (i) :
    bonus r (first g) i ≤ g i := by
  unfold bonus
  split
  · exact mono_first h.mono i
  omega

theorem Distances.before_cap (h : Distances L M p g) (r : Fin (k+1)) (i) :
    p i+before g r≤M := by
  cases r using Fin.cases with
  | zero =>
    rw [before,Fin.cons_zero]
    have := h.cap i
    omega
  | succ j =>
    rw [before,Fin.cons_succ]
    rcases le_total i j with u|u
    · exact (Nat.add_le_add_right (h.strict.monotone u) _).trans (h.cap j)
    exact (Nat.add_le_add_left (h.mono u) _).trans (h.cap i)

theorem Distances.map (h : Distances L M p g) (r : Fin (k+1)) :
    Contraction M (inputs r p g) (outputs r p g) := by
  constructor
  · intro i j ij
    have := h.strict ij
    have := h.mono ij.le
    have := h.bonus_le r i
    have := bonus_anti r (first g) ij.le
    unfold inputs
    omega
  · exact fun _ _ e => Nat.add_lt_add_right (h.strict e) _
  · intro i
    apply mem_Icc.mpr
    have := h.pos i
    have := h.cap i
    have := h.bonus_le r i
    rw [inputs]
    omega
  · intro i
    exact mem_Icc.mpr ⟨(h.pos i).trans_le (Nat.le_add_right _ _),h.before_cap r i⟩
  intro i j ij
  have := h.mono ij
  have := h.bonus_le r i
  have := bonus_anti r (first g) ij
  unfold inputs outputs
  omega

theorem Distances.right (h : Distances (floorAt r) M p g) :
    RightAt (inputs r p g) (outputs r p g) r := by
  intro i
  unfold inputs outputs bonus
  split
  · rename_i lt
    have l := mono_before h.mono lt
    have pos : 0<first g := by
      have ne : r≠0 := fun e => (Fin.not_lt_zero i.castSucc) (e ▸ lt)
      have a := h.low (⟨0,by omega⟩ : Fin k)
      rw [floorAt,ite_eq_right ne] at a
      rw [first,dite_eq_left (show 0<k by omega)]
      exact a
    have := h.pos i
    exact iff_of_true (by omega) lt
  rename_i ge
  have := before_mono h.mono (le_of_not_gt ge)
  exact iff_of_false (by omega) ge

def credit (d e : Fin k → ℕ) := first e - first d

def adjustment (r : Fin (k+1)) (d e : Fin k → ℕ) := before e r - before d r

theorem credit_eq (p g : Fin k → ℕ) (r : Fin (k+1)) :
    credit (inputs r p g) (outputs r p g)=before g r := by
  cases k with
  | zero =>
    have eq : r=0 := by omega
    simp [eq,before,credit,first]
  | succ k =>
    rw [credit,first_at,first_at,inputs,outputs,bonus,first_at,Fin.castSucc_zero]
    by_cases z : r=0
    · simp [z,before]
    rw [ite_eq_left (Fin.pos_of_ne_zero z)]
    omega

theorem Distances.adjust (h : Distances L M p g) (r : Fin (k+1)) (i) :
    bonus r (adjustment r (inputs r p g) (outputs r p g)) i=bonus r (first g) i := by
  cases r using Fin.cases with
  | zero => simp [bonus]
  | succ j =>
    have a := mono_first h.mono j
    have e : adjustment j.succ (inputs j.succ p g) (outputs j.succ p g)=first g := by
      simp only [adjustment,before,Fin.cons_succ,inputs,outputs,bonus,Fin.castSucc_lt_succ,
        ite_true]
      omega
    rw [e]

end WordBases.Pieces.WindowPoly.Path
