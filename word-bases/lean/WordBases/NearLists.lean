module
public import WordBases.TwoNear
public import WordBases.TailLengths

/-! The nine unordered triples with two short full rows. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window Multiplicity

def nineBase (mixed : Bool) : Finset (Finset ℕ) :=
  (pool (if mixed then lowRows else levelRows)).filter
    (fun S => ∀ x ∈ S, ∀ y ∈ S, x≠y → (wt x=2 ∧ x<8) ∨ (wt y=2 ∧ y<8))

theorem nine_explicit (mixed : Bool) : nineBase mixed =
    if mixed then {{2,3,5},{2,3,6},{1,3,6},{2,5,6},{4,5,6}}
    else {{3,5,6},{3,6,10},{5,6,10},{5,6,20}} := by
  cases mixed <;> decide +kernel

theorem paired_base (mixed : Bool) :
    paired mixed 0=(↑(nineBase mixed) : Set (Finset ℕ)) := by
  have eq : fiber (terminal mixed 0) =
      (↑(pool (if mixed then lowRows else levelRows)) : Set (Finset ℕ)) := by
    cases mixed
    · exact level_eq.symm
    have g : terminal true 0=![1,2,2] := by funext i; fin_cases i <;> rfl
    rw [g]
    exact low_eq.symm
  ext S
  simp only [paired,Set.mem_ofPred_eq,start_block,eq,nineBase,mem_coe,mem_filter,twoNear,near]
  rfl

theorem paired_lists (mixed : Bool) (j : ℕ) :
    paired mixed j = (up^[j]) '' (↑(nineBase mixed) : Set (Finset ℕ)) := by
  induction j with
  | zero => simp [paired_base]
  | succ j ih =>
    rw [paired_step,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem paired_count (mixed : Bool) (j : ℕ) :
    (paired mixed j).ncard=if mixed then 5 else 4 := by
  induction j with
  | zero =>
    rw [paired_base,Set.ncard_coe_finset]
    cases mixed <;> decide +kernel
  | succ j ih =>
    rw [paired_step,up_injective.injOn.ncard_image,ih]

def pairedLevel (mixed : Bool) (L : ℕ) : ℕ :=
  if L < 3 then 0 else if mixed then 5 else if L=3 then 1 else if L=4 then 3 else 4

private theorem chart_base (mixed : Bool) (L : ℕ) :
    (upto (paired mixed 0) L).ncard=pairedLevel mixed L := by
  rw [paired_base]
  have eq : upto (↑(nineBase mixed) : Set (Finset ℕ)) L =
      ↑((nineBase mixed).filter (fun S => ∀ x ∈ S, x<2^L)) := by
    ext S
    simp [upto]
  rw [eq,Set.ncard_coe_finset]
  by_cases h : L<5
  · interval_cases L <;> cases mixed <;> decide +kernel
  have e : ∀ S ∈ nineBase mixed, ∀ x ∈ S, x<2^5 := by cases mixed <;> decide +kernel
  rw [filter_true_of_mem (fun S hs x hx =>
    lt_of_lt_of_le (e S hs x hx) (Nat.pow_le_pow_right (by decide) (by omega)))]
  have c : (nineBase mixed).card=if mixed then 5 else 4 := by cases mixed <;> decide +kernel
  rw [c]
  unfold pairedLevel
  split_ifs <;> omega

theorem paired_chart (mixed : Bool) (j L : ℕ) :
    (upto (paired mixed j) L).ncard=pairedLevel mixed (L-j) := by
  induction j generalizing L with
  | zero => exact chart_base mixed L
  | succ j ih =>
    rw [paired_step]
    cases L with
    | zero =>
      have e : upto (up '' paired mixed j) 0 = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨⟨_,⟨⟨W,_,_,rfl⟩,_⟩,rfl⟩,len⟩
        have t := len (2*W 0+1) (mem_image_of_mem _ (mem_image_of_mem W (mem_univ 0)))
        rw [pow_zero] at t
        omega
      rw [e,Set.ncard_empty,Nat.zero_sub]
      rfl
    | succ L =>
      rw [up_clip,up_injective.injOn.ncard_image,ih,Nat.succ_sub_succ_eq_sub]

end WordBases.Pieces
