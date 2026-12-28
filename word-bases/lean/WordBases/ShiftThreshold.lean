module
public import WordBases.ShiftRangeCount

/-! Exactly four heavy rows are needed for unbounded first increments. The lower bounds hold simultaneously over a growing interval of heights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

noncomputable def arrivals (N H : ℕ) := (added 0 (N-H) (H-1)).ncard

theorem line_many (hs : 1≤s) (lo : 5≤H) (hi : H≤6*s+5) :
    s/2+1 ≤ arrivals (line s) H := by
  unfold arrivals
  by_cases f : H=5
  · subst H
    exact (show s/2+1≤s+1 by omega).trans (five s)
  have w : H≤line s := by unfold line;omega
  have split : ∃ d, H=2*d+6 ∨ H=2*d+7 := ⟨(H-6)/2,by omega⟩
  obtain ⟨d,e|e⟩ := split
  · have l := many_even (s:=s) (d:=d) (q:=line s-H) hs (by omega)
    rw [show H-1=2*d+5 by omega]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))) l
  have l := many_odd (s:=s) (d:=d) (q:=line s-H) hs (by omega)
  rw [show H-1=2*d+6 by omega]
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans l)

theorem simultaneously (k l : ℕ) : ∃ s, l≤s ∧
    ∀ H, 4≤H → H≤6*s+5 → k≤arrivals (line s) H := by
  obtain ⟨s,low,h⟩ := four k (l+2*k+1)
  refine ⟨s,by omega,?_⟩
  intro H lo hi
  by_cases z : H=4
  · subst H
    exact h
  exact le_trans (by omega : k≤s/2+1) (line_many (by omega) (by omega) hi)

theorem before_four (lo : 1≤H) (hi : H≤3) : arrivals N H≤1 := by
  unfold arrivals
  interval_cases H
  · rw [single_none];simp
  · rw [Double.none];simp
  rw [Triple.first_words]
  split <;> simp

theorem threshold (h : 1≤H) :
    (∀ k l, ∃ N, l≤N ∧ H≤N ∧ k≤arrivals N H) ↔ 4≤H := by
  constructor
  · intro all
    obtain ⟨N,_,_,large⟩ := all 2 0
    by_contra! small
    have := before_four (N:=N) h (by omega)
    omega
  intro lo k l
  obtain ⟨s,sl,all⟩ := simultaneously k (l+H)
  exact ⟨line s,by unfold line;omega,by unfold line;omega,all H lo (by omega)⟩


theorem common_width (k l : ℕ) : ∃ N, l≤N ∧ 14*k≤N ∧ 56≤N ∧
    ∀ H, 4≤H → 14*H≤N → k≤(added 0 (N-H) (H-1)).ncard := by
  obtain ⟨s,sl,all⟩ := simultaneously k (l+k+1)
  refine ⟨line s,by unfold line;omega,by unfold line;omega,by unfold line;omega,?_⟩
  intro H lo hi
  exact all H lo (by unfold line at hi;omega)

theorem unbounded (h : 1≤H) :
    (∀ k, ∃ q, k≤(added 0 q (H-1)).ncard) ↔ 4≤H := by
  constructor
  · intro all
    obtain ⟨q,large⟩ := all 2
    by_contra! small
    have u := before_four (N:=q+H) h (by omega)
    rw [arrivals,Nat.add_sub_cancel] at u
    omega
  intro lo k
  obtain ⟨N,_,_,large⟩ := (threshold h).mpr lo k 0
  exact ⟨N-H,large⟩

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
