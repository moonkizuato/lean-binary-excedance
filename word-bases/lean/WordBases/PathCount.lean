module
public import WordBases.PathSubsets

/-! Every positive determinant multiplicity, the exact support, the unique
maximum and an offset-independent lower bound for adjacent layers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {a : ℕ}

theorem distribution (q k : ℕ) (p : 0<a) (lim : a≤q+k+1) :
    (level q k a).ncard = (q+k+1-a+k).choose (2*k) +
      k*(q+k+1-a+k-1).choose (2*k) := by
  rw [level_count _ _ p,pattern_count _ _ p lim,total]

theorem initial (q k : ℕ) : (single 0 (profile q k)).ncard =
    (q+2*k).choose (2*k)+k*(q+2*k-1).choose (2*k) := by
  rw [← level_one,distribution _ _ (by decide) (by omega),
    show q+k+1-1+k=q+2*k by omega]

theorem translate (q k : ℕ) (p : 0<a) (lim : a≤q+1) :
    (level q k a).ncard=(single 0 (profile (q+1-a) k)).ncard := by
  rw [distribution _ _ p (by omega),initial,show q+k+1-a+k=q+1-a+2*k by omega]

theorem Chain.room {L M : ℕ} {x b : Fin k → ℕ} (h : Chain L M x b) : k≤M := by
  by_cases e : k=0
  · omega
  let i : Fin k := ⟨k-1,by omega⟩
  have mo : StrictMono x := fun i j ij => lt_of_lt_of_le (h.sep i) (h.next i j ij)
  have l := sorted_bound mo i
  change k-1≤x i at l
  have := h.sep i
  have := h.high i
  omega

theorem support (q k : ℕ) (p : 0<a) :
    (level q k a).Nonempty ↔ a≤q+1 := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨y,t,⟨hy,hi,ht,r,f,l⟩,_⟩ := pattern_complete p h
    obtain ⟨x,b,c,_⟩ := contract (n:=q+k+1) hy hi ht p f l
    have := c.room
    have := end_of_gap p l
    have := mem_Icc.mp (hi r)
    omega
  intro lim
  apply Set.nonempty_of_ncard_ne_zero
  rw [translate _ _ p lim,initial]
  have := Nat.choose_pos (show 2*k≤q+1-a+2*k by omega)
  omega

theorem unique_max (q k : ℕ) : ∃ S, level q k (q+1)={S} := by
  rw [← Set.ncard_eq_one,translate _ _ (by omega) le_rfl,initial,Nat.sub_self,
    zero_add,Nat.choose_self]
  by_cases h : k=0
  · simp [h]
  rw [Nat.choose_eq_zero_of_lt (show 2*k-1<2*k by omega),mul_zero,add_zero]

theorem everywhere_lower (q k m : ℕ) :
    (q+2*k).choose (2*k)+k*(q+2*k-1).choose (2*k) ≤
      (single m (profile q k)).ncard := by
  rw [← initial]
  apply zero_le_offset
  intro i
  cases i using Fin.addCases <;> simp only [profile,Fin.append_left,Fin.append_right] <;> omega

end WordBases.Pieces.WindowPoly.Path
