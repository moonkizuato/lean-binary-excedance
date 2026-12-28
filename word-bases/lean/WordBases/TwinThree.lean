module
public import WordBases.TwinCount
public import WordBases.SingleProduct

/-! The exceptional width three. A pair of short full words allows the
existing unbounded-height descent, then one further word is excluded. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Finset
variable {n m : ℕ}

private theorem three_filter (m : ℕ) :
    single m (twinProfile 1) =
    {S ∈ paired true m | ∀ x ∈ S, x<2^(wt x+1)} := by
  have e : terminal true m=raised m (twinProfile 1) := by
    funext i
    fin_cases i <;> rfl
  ext S
  simp only [single,paired,Set.mem_ofPred_eq,e]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  obtain ⟨⟨W,_,w,rfl⟩,cap⟩ := h
  have full (j : Fin 2) : near m (W j.succ) := by
    have t : wt (W j.succ)=m+2 := by rw [w,raised,twinProfile,Fin.cons_succ]
    have u := cap (W j.succ) (mem_image_of_mem W (mem_univ _))
    rw [t] at u
    exact ⟨t,u⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  cases i using Fin.cases with
  | succ i => exact Or.inl (full _)
  | zero =>
    cases j using Fin.cases with
    | succ j => exact Or.inr (full _)
    | zero => exact (ne rfl).elim

private theorem three_raise (m : ℕ) :
    single (m+1) (twinProfile 1) = up '' single m (twinProfile 1) := by
  apply Set.Subset.antisymm _ (single_lift (fun i => (twin_bounds 1 i).2) _)
  rw [three_filter,three_filter,paired_step]
  rintro _ ⟨⟨S,h,rfl⟩,cap⟩
  refine ⟨S,⟨h,?_⟩,rfl⟩
  intro x hx
  have u := cap (2*x+1) (mem_image_of_mem _ hx)
  rw [wt_odd,pow_succ] at u
  omega

theorem twin_three (m : ℕ) : (single m (twinProfile 1)).ncard=4 := by
  induction m with
  | zero =>
    let C := (nineBase true).filter (fun S => ∀ x ∈ S, x<2^(wt x+1))
    have e : single 0 (twinProfile 1) = (↑C : Set (Finset ℕ)) := by
      rw [three_filter,paired_base]
      ext S
      simp only [Set.mem_ofPred_eq,C,mem_coe,mem_filter]
    rw [e,Set.ncard_coe_finset]
    unfold C
    rw [nine_explicit]
    decide +kernel
  | succ m ih =>
    rw [three_raise,up_injective.injOn.ncard_image,ih]

end WordBases.Pieces.WindowPoly
