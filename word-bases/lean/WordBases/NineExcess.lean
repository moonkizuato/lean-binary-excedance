module
public import WordBases.OuterList
public import WordBases.EightExcess
public import WordBases.PairGrowth

/-! Conditional on the height-five Boolean checks and both cover
statements, the unknown four-word total is the only parameter left
through arity nine. There is no assumption about higher pieces. -/
@[expose] public section
namespace WordBases.Pieces
open Window
variable {j L m : ℕ}

theorem eight_local_count (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    (start : 2≤j) (stop : j≤6) (room : j+8≤L) : choices j L = 15 := by
  by_cases h : j≤5
  · exact local_counts a b cert start h room
  obtain rfl : j=6 := by omega
  obtain ⟨k,rfl⟩ : ∃ k, L=k+1 := ⟨L-1,by omega⟩
  rw [choices_of_safe (j:=5) (Descent.safe_eight eight)]
  exact local_counts a b cert (by decide) le_rfl (by omega)

theorem eight_local_split (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    (start : 2≤j) (stop : j≤6) (room : j+8≤L) :
    (bounded j (same j) L).ncard=7 ∧ (bounded j (lower j) L).ncard=8 :=
  (choices_iff start room).mp (eight_local_count a b cert eight start stop room)

theorem through_nine (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    (size : 2≤m) (stop : m≤9) (room : m+5≤L) :
    (visible m L).ncard = modelCount (visible 4 L).ncard m := by
  refine model_exact size room rfl ?_
  intro j hj top
  exact (eight_local_count a b cert eight hj (by omega) (L:=L) (by omega)).le

theorem nine_excess (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    (room : 14≤L) (δ : ℕ) (four : (visible 4 L).ncard=130+δ) :
    (visible 9 L).ncard=16720+83*δ := by
  obtain ⟨_,x,y,z⟩ := eight_excess a b cert (by omega) δ four
  have f := exact_step 4 L (by omega)
  norm_num only [Nat.reduceAdd] at f
  rw [x,y,z,eight_local_count a b cert eight (j:=6) (by decide) le_rfl (by omega)] at f
  omega

theorem total_through_nine (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8) (four : (bases 4).Finite)
    (size : 2≤m) (stop : m≤9) :
    (allShort m).Finite ∧ (allShort m).ncard=modelCount (bases 4).ncard m := by
  obtain ⟨M,h⟩ := upto_eventually four
  apply remove_cap (M:=M+14)
  intro L hL
  rw [through_nine a b cert eight size stop (by omega),four_upto,h L (by omega)]

theorem total_nine (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    (δ : ℕ) (four : (bases 4).ncard=130+δ) :
    (allShort 9).ncard=16720+83*δ := by
  have fin := Set.finite_of_ncard_ne_zero (show (bases 4).ncard ≠ 0 by omega)
  obtain ⟨M,h⟩ := upto_eventually fin
  refine (remove_cap (m:=9) (M:=M+14) (N:=16720+83*δ) ?_).2
  intro L hL
  apply nine_excess a b cert eight (by omega) δ
  rw [four_upto,h L (by omega),four]

theorem later_beyond_eight (a : cleared=true) (b : checkedMix=true)
    (cert : Descent.Cover) (eight : Descent.Cover8)
    {h s r x y : ℕ} (pair : Later h s r x y) : 9≤h := by
  obtain ⟨k,M,e,p,l,_,g⟩ := pair.extra
  by_contra! small
  have := eight_local_count a b cert eight p (by omega) l
  omega

end WordBases.Pieces
