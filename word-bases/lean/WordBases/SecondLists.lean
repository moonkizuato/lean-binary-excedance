module
public import WordBases.SecondOrder
public import WordBases.NearLists

/-! The equal-weight catalogue at cap h+2 is complete for every
height h. No congruence search or height cutoff enters the result. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window Multiplicity

def equalFour : Finset (Finset ℕ) := {{3,5,6},{3,6,10},{5,6,10},{9,10,12}}

theorem equal_four_base :
    bounded 0 (terminal false 0) 4=(↑equalFour : Set (Finset ℕ)) := by
  have eq : fiber (terminal false 0)=(↑(pool levelRows) : Set (Finset ℕ)) := level_eq.symm
  have test : (pool levelRows).filter (fun S => ∀ x ∈ S, x<16)=equalFour := by decide +kernel
  rw [← test]
  ext S
  simp only [bounded,Set.mem_ofPred_eq,start_block,eq,mem_coe,mem_filter]
  rfl

theorem equal_two_step (j : ℕ) :
    bounded (j+1) (terminal false (j+1)) (j+4+1)=
      up '' bounded j (terminal false j) (j+4) := by
  apply strip_ending
  intro W d w len
  rw [oriented,neg_sq] at d
  have a (i : Fin 3) : wt (W i)=j+3 := w i
  have b (i : Fin 3) := len (W i) (mem_image_of_mem W (mem_univ i))
  exact Head.Second.all_equal (h:=j+3) (by omega) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) d

theorem equal_four_lists (j : ℕ) :
    bounded j (terminal false j) (j+4)=(up^[j]) '' (↑equalFour : Set (Finset ℕ)) := by
  induction j with
  | zero => simp [equal_four_base]
  | succ j ih =>
    rw [show j+1+4=j+4+1 by omega,equal_two_step,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem equal_four_count (j : ℕ) : (bounded j (terminal false j) (j+4)).ncard=4 := by
  rw [equal_four_lists,(up_injective.iterate j).injOn.ncard_image,Set.ncard_coe_finset]
  decide +kernel

theorem one_more_bit (j : ℕ) :
    choices j (j+4)=4+(bounded j (terminal true j) (j+4)).ncard :=
  congrArg (· + (bounded j (terminal true j) (j+4)).ncard) (equal_four_count j)

end WordBases.Pieces
