module
public import WordBases.Strip
public import WordBases.Outside

/-! Exact multiplicative law for a terminal equal triple, including equality
in the forty-two example. Cardinalities count unordered sets, even when the
weights repeat. All upper bounds here explicitly carry the census premise. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Finset Multiplicity
open scoped ENat
variable {j : ℕ} {b : Fin j → ℕ}

def attachThree (b : Fin j → ℕ) : Fin (j+3) → ℕ :=
  Fin.append b (fun _ => j+2)

def glue (j : ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  p.1 ∪ p.2.image (fun x => appendOnes x j)

theorem glue_eq (X : Fin j → ℕ) (Z : Fin 3 → ℕ) :
    glue j (codes X,codes Z) = codes (join X Z) := by
  ext x
  simp only [glue,mem_union,mem_image,join_mem]

private theorem glue_inj (b : Fin j → ℕ) :
    Set.InjOn (glue j) (fiber b ×ˢ uniformBases 3) := by
  rintro ⟨S,T⟩ ⟨⟨X,u,_,rfl⟩,⟨Z,_,_,rfl⟩⟩ ⟨P,Q⟩ ⟨⟨X',u',_,rfl⟩,⟨Z',_,_,rfl⟩⟩ e
  rw [glue_eq,glue_eq] at e
  obtain ⟨a,c⟩ := join_injective u u' e
  exact Prod.ext a c

theorem decomposition (checked : cleared = true) (small : j ≤ 3)
    (ok : ∀ i, b i < j) :
    fiber (attachThree b) = glue j '' (fiber b ×ˢ uniformBases 3) := by
  ext S
  constructor
  · rintro ⟨W,u,w,rfl⟩
    let X (i : Fin j) := W (i.castAdd 3)
    let Y (i : Fin 3) := W (Fin.natAdd j i)
    have first (i : Fin j) : wt (X i) = b i := by
      unfold X
      rw [w,attachThree,Fin.append_left]
    have last (i : Fin 3) : wt (Y i) = j+2 := by
      unfold Y
      rw [w,attachThree,Fin.append_right]
    have eq : Fin.append X Y = W := Fin.append_castAdd_natAdd
    have a : Sharp.IsUnitFamily (Fin.append X Y) := eq.symm ▸ u
    obtain ⟨x,y⟩ := (Tiles.append_unit X Y (fun i => (first i).trans_lt (ok i))
      (fun i => by rw [last]; omega)).mp a
    obtain ⟨Z,z,s,t⟩ := strip_triple checked small Y last y
    refine ⟨(codes X,codes Z),⟨⟨X,x,first,rfl⟩,⟨Z,z,s,rfl⟩⟩,?_⟩
    rw [glue_eq,join,← t,eq]
  · rintro ⟨⟨S,T⟩,⟨⟨X,u,v,rfl⟩,⟨Z,a,c,rfl⟩⟩,rfl⟩
    refine ⟨join X Z,join_unit u a,?_,glue_eq _ _⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [join_left,v,attachThree,Fin.append_left]
    | right i =>
      rw [join_right,wt_append,c,attachThree,Fin.append_right]
      omega

/-- An equal triple multiplies the full count by exactly seven. -/
theorem times_seven (checked : cleared = true) (small : j ≤ 3)
    (ok : ∀ i, b i < j) :
    (fiber (attachThree b)).encard = (fiber b).encard * 7 := by
  rw [decomposition checked small ok,(glue_inj b).encard_image,Set.encard_prod]
  have fin : (uniformBases 3).Finite := Set.finite_of_ncard_ne_zero (by rw [uniform_three]; decide)
  rw [← fin.cast_ncard_eq,uniform_three,Nat.cast_ofNat]

theorem forty_two_exact (checked : cleared = true) :
    (fiber ![1,2,2,5,5,5]).encard = 42 := by
  have e : attachThree ![1,2,2] = ![1,2,2,5,5,5] := by
    funext i
    fin_cases i <;> rfl
  rw [← e,times_seven checked (by decide) (by decide),six_exact]
  norm_num

theorem forty_nine_exact (checked : cleared = true) :
    (fiber ![2,2,2,5,5,5]).encard = 49 := by
  have e : attachThree ![2,2,2] = ![2,2,2,5,5,5] := by
    funext i
    fin_cases i <;> rfl
  have eq : fiber ![2,2,2] = uniformBases 3 := by
    have t : (![2,2,2] : Fin 3 → ℕ) = (fun _ => 3-1) := by
      funext i
      fin_cases i <;> rfl
    rw [t]
    rfl
  have fin : (uniformBases 3).Finite := Set.finite_of_ncard_ne_zero (by rw [uniform_three]; decide)
  rw [← e,times_seven checked (by decide) (by decide),eq,← fin.cast_ncard_eq,uniform_three]
  norm_num

/-- The old eleven-bit construction accounts for every solution. -/
theorem eleven_complete (checked : cleared = true) :
    limited ![1,2,2,5,5,5] 11 = fiber ![1,2,2,5,5,5] :=
  (Allotment.limited_finite _ _).eq_of_subset_of_encard_le (fun _ h => h.1)
    (by rw [forty_two_exact checked]; exact forty_two)

end Window
end WordBases
