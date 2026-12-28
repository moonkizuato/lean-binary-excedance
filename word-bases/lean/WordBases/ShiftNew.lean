module
public import WordBases.ShiftData
public import WordBases.EdgeAll

/-! Distinguish inherited word sets by the common last bit. This works
at every positive offset, including the empty light layer. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

def added (m q k : ℕ) : Set (Finset ℕ) :=
  single (m+1) (profile q k) \ (up '' single m (profile q k))

def Boundary (m : ℕ) (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) : Prop :=
  (∃ i, e i=q+(k+(m+1))) ∨ (∃ r, y r=q+(k+(m+1))+1)

theorem edge_last (h : ℕ) : nodeWord h (h+1)%2=0 := by
  simp [nodeWord,letter,RisingRows.appendOnes]

theorem Boundary.new (b : Boundary m e y) :
    codes (liftWords (m+1) e y) ∉ up '' single m (profile q k) := by
  rintro ⟨S,_,eq⟩
  have odd (i) : liftWords (m+1) e y i%2≠0 := by
    have p : liftWords (m+1) e y i ∈ up S := by
      rw [eq];exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨z,_,g⟩ := mem_image.mp p
    omega
  rcases b with ⟨i,h⟩|⟨i,h⟩
  · have p := odd (i.castAdd (k+1))
    have l := i.isLt
    rw [liftWords,Fin.append_left,Function.comp_apply,
      show e i=m+1+(q+k-1)+1 by omega,edge_last] at p
    contradiction
  have p := odd (Fin.natAdd q i)
  rw [liftWords,Fin.append_right,Function.comp_apply,
    show y i=m+1+(q+k)+1 by omega,edge_last] at p
  contradiction

theorem inherited (lo : Bounded (q+(k+(m+1))) e) (hi : Bounded (q+(k+(m+1))+1) y)
    (d : (Tiles.diagonal (m+1) (liftWords (m+1) e y)).det.natAbs=1)
    (b : ¬Boundary m e y) : codes (liftWords (m+1) e y) ∈ up '' single m (profile q k) := by
  have l : Bounded (q+(k+m)) e := by
    intro i
    have a := mem_Icc.mp (lo i)
    have c : e i≠q+(k+(m+1)) := fun g => b (Or.inl ⟨i,g⟩)
    exact mem_Icc.mpr (by omega)
  have h : Bounded (q+(k+m)+1) y := by
    intro i
    have a := mem_Icc.mp (hi i)
    have c : y i≠q+(k+(m+1))+1 := fun g => b (Or.inr ⟨i,g⟩)
    exact mem_Icc.mpr (by omega)
  have bits : liftWords (m+1) e y=fun i => 2*liftWords m e y i+1 := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [liftWords,Fin.append_left,Function.comp_apply]
      simpa only [Nat.zero_add,show m+1+(q+k-1)=1+(m+(q+k-1)) by omega] using
        Edge.push_node 0 (mem_Icc.mp (light_cap l i)).2
    | right i =>
      simp only [liftWords,Fin.append_right,Function.comp_apply]
      have := mem_Icc.mp (h i)
      simpa only [Nat.zero_add,show m+1+(q+k)=1+(m+(q+k)) by omega] using
        Edge.push_node (h:=m+(q+k)) (w:=y i) 0 (by omega)
  have same : (Tiles.diagonal m (liftWords m e y)).det.natAbs=1 := by
    have top (i) : wt (liftWords m e y i)<m+(q+(k+1)) := by
      rw [lift_weight l h]
      cases i using Fin.addCases <;> simp only [profile,Fin.append_left,Fin.append_right] <;> omega
    rw [bits] at d
    have a := lift_det m (liftWords m e y) top
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with g|g <;> simpa only [g,Int.natAbs_neg] using d
  refine ⟨_,realizes l h same,?_⟩
  rw [bits]
  simp [up,codes,image_image,Function.comp_def]

end WordBases.Pieces.WindowPoly.Path.Shift
