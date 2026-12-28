module
public import WordBases.ThinStep
public import WordBases.TerminalSets

/-! Exact lists at every height under a cap on the full rows only. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window Multiplicity
variable {j : ℕ}

/-- No bound is imposed on the lighter word. -/
def thinTerminal (mixed : Bool) (j : ℕ) : Set (Finset ℕ) :=
  {S ∈ block j (terminal mixed j) | ∀ x ∈ S, wt x=j+2 → x < 2^(j+3)}

private theorem box (mixed : Bool) (j : ℕ) (W : Fin 3 → ℕ)
    (d : (Tiles.diagonal j W).det ^ 2 = 1)
    (w : ∀ i, wt (W i)=terminal mixed j i)
    (len : ∀ x ∈ codes W, wt x=j+2 → x < 2^(j+3)) :
    (∀ x ∈ codes W, x < 2^(j+3)) ∧ (1≤j → W 0%2=1 ∧ W 1%2=1 ∧ W 2%2=1) := by
  rw [oriented,neg_sq] at d
  have first : wt (W 0)=j+2 ∨ wt (W 0)+1=j+2 := by
    rw [w]; cases mixed
    · exact .inl rfl
    · exact .inr rfl
  have mid : wt (W 1)=j+2 := by rw [w]; cases mixed <;> rfl
  have last : wt (W 2)=j+2 := by rw [w]; cases mixed <;> rfl
  have l (i : Fin 3) := len (W i) (mem_image_of_mem W (mem_univ _))
  have r := Head.Thin.drop_one first mid last (l 0) (l 1 mid) (l 2 last) d
  refine ⟨?_,fun h => r.2 (by omega)⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact r.1
  · exact l 1 mid
  · exact l 2 last

theorem thin_eq (mixed : Bool) (j : ℕ) :
    thinTerminal mixed j=bounded j (terminal mixed j) (j+3) := by
  ext S
  constructor
  · rintro ⟨⟨W,d,w,rfl⟩,len⟩
    exact ⟨⟨W,d,w,rfl⟩,(box mixed j W d w len).1⟩
  exact fun h => ⟨h.1,fun t ht _ => h.2 t ht⟩

theorem strip_ending (mixed : Bool) (j L : ℕ)
    (endings : ∀ W : Fin 3 → ℕ, (Tiles.diagonal (j+1) W).det ^ 2=1 →
      (∀ i, wt (W i)=terminal mixed (j+1) i) →
      (∀ x ∈ codes W, x < 2^(L+1)) → W 0%2=1 ∧ W 1%2=1 ∧ W 2%2=1) :
    bounded (j+1) (terminal mixed (j+1)) (L+1) = up '' bounded j (terminal mixed j) L := by
  apply Set.Subset.antisymm _ (lift_block (terminal_top mixed j) (terminal_step mixed j) L)
  rintro S ⟨⟨W,d,w,rfl⟩,len⟩
  obtain ⟨a,b,c⟩ := endings W d w len
  rw [oriented,neg_sq] at d
  let V (i : Fin 3) := W i/2
  have e (i : Fin 3) : W i=2*V i+1 := by
    unfold V
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
  have wtV (i) : wt (V i) = terminal mixed j i := by
    have t := w i
    rw [e,wt_odd,terminal_step] at t
    omega
  have top (i) : wt (V i) ≤ j+2 := (wtV i).trans_le (terminal_top ..)
  refine ⟨codes V,⟨⟨V,?_,wtV,rfl⟩,?_⟩,?_⟩
  · rw [oriented,neg_sq]
    rw [e 0,e 1,e 2,minor_append (top 0) (top 1) (top 2)] at d
    exact d
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have t := len (W i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    rw [e,pow_succ] at t
    omega
  · unfold up codes
    rw [image_image]
    exact congrArg (fun f : Fin 3 → ℕ => univ.image f) (funext (fun i => (e i).symm))

theorem thin_step (mixed : Bool) (j : ℕ) :
    bounded (j+1) (terminal mixed (j+1)) (j+3+1) =
      up '' bounded j (terminal mixed j) (j+3) := by
  apply strip_ending
  intro W d w len
  exact (box mixed (j+1) W d w (fun t h _ => len t h)).2 (by omega)

theorem start_block (mixed : Bool) :
    block 0 (terminal mixed 0) = fiber (terminal mixed 0) := by
  have eq (W : Fin 3 → ℕ) : Tiles.diagonal 0 W = blockMatrix W := by
    ext i j
    simp [Tiles.diagonal,blockMatrix]
  ext S
  constructor
  · rintro ⟨W,d,w,rfl⟩
    rw [eq] at d
    refine ⟨W,(unit_iff_blocks W).mpr ⟨?_,d⟩,w,rfl⟩
    intro i
    rw [w]
    exact Nat.lt_succ_of_le (terminal_top mixed 0 i)
  rintro ⟨W,d,w,rfl⟩
  exact ⟨W,by rw [eq]; exact ((unit_iff_blocks W).mp d).2,w,rfl⟩

def sixBase (mixed : Bool) : Finset (Finset ℕ) :=
  (pool (if mixed then lowRows else levelRows)).filter (fun S => ∀ x ∈ S, x<8)

theorem thin_base (mixed : Bool) :
    bounded 0 (terminal mixed 0) 3=(↑(sixBase mixed) : Set (Finset ℕ)) := by
  have eq : fiber (terminal mixed 0) =
      (↑(pool (if mixed then lowRows else levelRows)) : Set (Finset ℕ)) := by
    cases mixed
    · exact level_eq.symm
    have g : terminal true 0=![1,2,2] := by funext i; fin_cases i <;> rfl
    rw [g]
    exact low_eq.symm
  ext S
  simp only [bounded,Set.mem_ofPred_eq,start_block,eq,sixBase,mem_coe,mem_filter]
  rfl

theorem thin_lists (mixed : Bool) (j : ℕ) :
    thinTerminal mixed j = (up^[j]) '' (↑(sixBase mixed) : Set (Finset ℕ)) := by
  rw [thin_eq]
  induction j with
  | zero => simp [thin_base]
  | succ j ih =>
    rw [show j+1+3=j+3+1 by omega,thin_step,ih,Set.image_image,
      Function.iterate_succ']
    rfl

theorem thin_count (mixed : Bool) (j : ℕ) :
    (bounded j (terminal mixed j) (j+3)).ncard=if mixed then 5 else 1 := by
  induction j with
  | zero =>
    rw [thin_base,Set.ncard_coe_finset]
    cases mixed <;> decide +kernel
  | succ j ih =>
    rw [show j+1+3=j+3+1 by omega,thin_step,up_injective.injOn.ncard_image,ih]

theorem choices_six (j : ℕ) : choices j (j+3)=6 := by
  exact congrArg₂ (·+·) (thin_count false j) (thin_count true j)

theorem edge_six (start : 2≤j) :
    (visible (j+3) (j+3)).ncard =
      (visible (j+2) (j+3)).ncard + (visible (j+1) (j+3)).ncard +
      (visible j (j+3)).ncard * 6 := by
  rw [visible_rec start (by omega),choices_six]

end WordBases.Pieces
