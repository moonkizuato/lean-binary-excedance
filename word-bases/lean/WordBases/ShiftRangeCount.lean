module
public import WordBases.ShiftCenters

/-! Two independent parameters count the outer marks and the position of the central block. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

abbrev Marks (d : ℕ) := Fin (2*d+1) → ℕ
abbrev Data (s d : ℕ) := Fin (s/2+1) × Marks d

def data (s d : ℕ) : Set (Data s d) :=
  Set.univ ×ˢ sorted (6*s-1) (2*d+1)

theorem data_count (s d : ℕ) :
    (data s d).ncard=(s/2+1)*(6*s-1).choose (2*d+1) := by
  rw [data,Set.ncard_prod,sorted_count];simp [Set.ncard_univ]

def wrap (z : Data s d) (C : Strip k) :=
  enclose (line s) (outer (start s z.1) z.2) C

theorem wrap_ok {z : Data s d} {C : Strip k} (hs : 1≤s) (mem : z ∈ data s d)
    (pos : 0<k) (ok : Center (line s) (start s z.1) C) :
    Center (line s) 0 (wrap z C) := by
  have l : 6*s≤start s z.1 := by unfold start;have := z.1.isLt;omega
  have f : Sorted (start s z.1-1) z.2 := by
    have g : Sorted (6*s-1) z.2 := mem.2
    exact ⟨g.strict,fun i => (g.bound i).trans_le (by omega)⟩
  have p : 0<start s z.1 := by omega
  exact ok.outside pos (line_odd s) (by omega) (outer_span p f) (outer_inner p f)

theorem wrap_read {z t : Data s d} {C D : Strip k}
    (h : wrap z C=wrap t D) (index : C=D → z.1.val=t.1.val) : z=t := by
  obtain ⟨f,e⟩ := enclose_read h
  have a := index e
  rw [a] at f
  exact Prod.ext (Fin.ext a) (outer_inj f)

theorem many_even (hs : 1≤s) (dim : q+(2*d+6)=line s) :
    (s/2+1)*(6*s-1).choose (2*d+1) ≤ (added 0 q (2*d+5)).ncard := by
  rw [← data_count,show 2*d+5=d+1+3+(d+1) by omega]
  apply count_by (fun z : Data s d => wrap z (evenStrip s z.1)) _ _ (by omega)
    (line_odd s) (by omega)
  · intro z h
    exact wrap_ok hs h (by decide) (even_ok (by have := z.1.isLt;omega))
  intro z _ t _ e
  exact wrap_read e even_read

theorem many_odd (hs : 1≤s) (dim : q+(2*d+7)=line s) :
    (s+1)*((s/2+1)*(6*s-1).choose (2*d+1)) ≤ (added 0 q (2*d+6)).ncard := by
  let U := (Set.univ : Set (Fin (s+1))) ×ˢ data s d
  have size : U.ncard=(s+1)*((s/2+1)*(6*s-1).choose (2*d+1)) := by
    unfold U
    rw [Set.ncard_prod,data_count];simp [Set.ncard_univ]
  rw [← size,show 2*d+6=d+1+4+(d+1) by omega]
  apply count_by (fun z : Fin (s+1) × Data s d => wrap z.2 (oddStrip s z.2.1 z.1))
    _ _ (by omega) (line_odd s) (by omega)
  · intro z h
    exact wrap_ok hs h.2 (by decide) (odd_ok (by have := z.2.1.isLt;omega) (by have := z.1.isLt;omega))
  intro z _ t _ e
  have g := odd_read (enclose_read e).2
  exact Prod.ext (Fin.ext g.2) (wrap_read e (fun _ => g.1))

theorem five (s : ℕ) : s+1 ≤ (added 0 (line s-5) 4).ncard := by
  have size : (Set.univ : Set (Fin (s+1))).ncard=s+1 := by simp [Set.ncard_univ]
  rw [← size]
  apply count_by (fun w : Fin (s+1) => oddStrip s s w) _ _ (by decide)
    (line_odd s) (by unfold line;omega)
  · intro w _
    have h := odd_ok (le_refl s) (show w.val≤s by omega)
    simpa [start] using h
  intro i _ j _ e
  exact Fin.ext (odd_read e).2

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
