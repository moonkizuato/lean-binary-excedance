module
public import WordBases.ShiftTripleUnique

/-! For three heavy words the only first arrival in any width is an
explicit six-word set. Row order is immaterial. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


def special : Pair 2 := (![2,3,5],![3,5,6])

theorem score_three (n : ℕ) (y x : Fin 3 → ℕ) :
    score n y x = piece n (x 0) (y 0) + piece n (x 1) (y 1-y 0) +
      piece n (x 2) (y 2-y 1) := by
  rw [score,Fin.sum_univ_three];rfl

theorem only_key (q : ℕ) (p : Pair 2) : p ∈ keys q 2 ↔ q=3 ∧ p=special := by
  obtain ⟨x,y⟩ := p
  constructor
  · rintro ⟨a,d⟩
    change (score (q+3) y x).natAbs=1 at d
    rw [score_three] at d
    have w : Hit (q+3) (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) :=
      ⟨⟨a.low 0,a.sep 0,a.next 0 1 (by decide),a.sep 1,a.next 1 2 (by decide),
        a.sep 2,a.high 2⟩,d⟩
    obtain ⟨n,a0,b0,a1,b1,a2,b2⟩ := hit_iff.mp w
    refine ⟨by omega,Prod.ext ?_ ?_⟩
    · change x=![2,3,5]
      funext i
      fin_cases i <;> assumption
    change y=![3,5,6]
    funext i
    fin_cases i <;> assumption
  rintro ⟨rfl,e⟩
  rw [e]
  constructor
  · constructor <;> decide +kernel
  rw [score_three]
  exact (hit_iff.mpr (by unfold winner;decide +kernel)).unit

theorem first_words (q : ℕ) :
    added 0 q 2=if q=3 then ({({31,59,62,111,123,125} : Finset ℕ)} : Set (Finset ℕ)) else ∅ := by
  rw [first_list]
  by_cases h : q=3
  · subst q
    have f : keys 3 2={special} := by ext p;simp [only_key]
    have u : encode 3 special=({31,59,62,111,123,125} : Finset ℕ) := by decide +kernel
    rw [f,Set.image_singleton,u,ite_eq_left rfl]
  have f : keys q 2=∅ := by ext p;simp [only_key,h]
  simp [h,f]

theorem total (q : ℕ) : (single 1 (profile q 2)).ncard =
    (q+4).choose 4+2*(q+3).choose 4 + if q=3 then 1 else 0 := by
  rw [count_step 0,first_words,initial,show q+2*2-1=q+3 by omega]
  split_ifs <;> simp

theorem increment : (single 0 (profile 3 2)).ncard=65 ∧
    (single 1 (profile 3 2)).ncard=66 := by
  rw [initial,total];decide +kernel

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
