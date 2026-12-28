module
public import WordBases.PathSlots

/-! Standardize an alternating chain by shifting the i-th pair by i. This
changes weak inequalities to strict ones and is reversible. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

def joinPairs (L : ℕ) (x b : Fin k → ℕ) (i : Fin (2*k)) :=
  let j : Fin k := ⟨i.val/2,by omega⟩
  (if i.val%2=0 then x j else b j)+j.val-L

theorem join_even (L : ℕ) (x b : Fin k → ℕ) (i) :
    joinPairs L x b (evenSlot i)=x i+i.val-L := by
  have e : (⟨2*i.val/2,by omega⟩ : Fin k)=i := Fin.ext (by simp)
  simp only [joinPairs,evenSlot,e,show 2*i.val%2=0 by omega,ite_true]
  omega

theorem join_odd (L : ℕ) (x b : Fin k → ℕ) (i) :
    joinPairs L x b (oddSlot i)=b i+i.val-L := by
  have e : (⟨(2*i.val+1)/2,by omega⟩ : Fin k)=i := Fin.ext (by dsimp;omega)
  simp only [joinPairs,oddSlot,e,show (2*i.val+1)%2≠0 by omega,ite_false]
  omega

theorem Chain.join_sorted (h : Chain L M x b) : Sorted (M+k-L) (joinPairs L x b) := by
  constructor
  · intro u v lt
    obtain ⟨i,rfl|rfl⟩ := slots u <;> obtain ⟨j,rfl|rfl⟩ := slots v <;>
      simp only [join_even,join_odd] <;>
      simp only [Fin.lt_def,evenSlot,oddSlot] at lt <;>
      have l := h.low i <;> have s := h.sep i <;> have t := h.sep j
    · have := h.next i j (by rw [Fin.lt_def];omega)
      omega
    · by_cases ij : i < j
      · have := h.next i j ij
        omega
      have e : i=j := by rw [Fin.ext_iff];rw [Fin.lt_def] at ij;omega
      rw [← e]
      omega
    · have := h.next i j (by rw [Fin.lt_def];omega)
      omega
    have := h.next i j (by rw [Fin.lt_def];omega)
    omega
  intro u
  obtain ⟨i,rfl|rfl⟩ := slots u <;>
    simp only [join_even,join_odd] <;>
    have l := h.low i <;> have s := h.sep i <;> have t := h.high i <;> omega

theorem Chain.join_back (h : Chain L M x b) :
    firsts L (joinPairs L x b)=x ∧ lasts L (joinPairs L x b)=b := by
  constructor
  · funext i
    rw [firsts,join_even]
    have := h.low i
    omega
  funext i
  rw [lasts,join_odd]
  have := h.low i
  have := h.sep i
  omega

theorem join_slots (L : ℕ) {f : Fin (2*k) → ℕ} (h : StrictMono f) :
    joinPairs L (firsts L f) (lasts L f)=f := by
  funext u
  obtain ⟨i,rfl|rfl⟩ := slots u
  · rw [join_even,firsts_exact L h]
  rw [join_odd,lasts_exact L h]

end WordBases.Pieces.WindowPoly.Path
