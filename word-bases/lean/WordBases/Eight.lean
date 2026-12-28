module
public import WordBases.Mixed

/-! A mixed triple at offset three has eight completions. Six come from
appending 111 to a smaller solution. Two more have no such common suffix. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Finset Multiplicity
open scoped ENat
variable {r m n : ℕ}

def eightRows : List (Fin 3 → ℕ) :=
  (![39,31,91] :: ![39,31,155] :: lowRows.map (fun W i => appendOnes (W i) 3))

private theorem trim {a : Gaps} (ha : ¬abnormal a) :
    word a = appendOnes (word (a.drop 3)) 3 := by
  have e : a.take 3 = [0,0,0] := not_not.mp ha
  have shape := List.take_append_drop 3 a
  rw [e] at shape
  conv => lhs; rw [← shape]
  simp only [List.cons_append,List.nil_append,word,pow_zero,one_mul,appendOnes]
  omega

private theorem read_small {x : Gaps} (h : x.length = 4) :
    lowerRow (columns x) = rowAt 5 (word x) := by
  have a : B (word x) 6 = 0 := B_above (by rw [word_wt,h]; decide)
  rw [columns_eq,h]
  simp only [lowerRow,rowAt,a]

private theorem three (Z : Fin 3 → ℕ) : codes Z = {Z 0,Z 1,Z 2} := by
  ext x
  simp [codes,Fin.exists_fin_succ,eq_comm]

private theorem signed_mix (checked : checkedMix = true) (a : wt r=4) (b : wt m=5)
    (c : wt n=5) (u : minor 5 r m n = 1) : ({r,m,n} : Finset ℕ) ∈ pool eightRows := by
  obtain ⟨x,rfl⟩ := word_exists r
  obtain ⟨y,rfl⟩ := word_exists m
  obtain ⟨z,rfl⟩ := word_exists n
  rw [word_wt] at a b c
  have e : mixedData x y z := by
    refine ⟨a,b,c,?_⟩
    rw [read_small a,columns_eq,columns_eq,b,c]
    exact u
  rcases mixed_form checked e with ⟨ha,hb,hc⟩|special
  · let Z : Fin 3 → ℕ := ![word (x.drop 3),word (y.drop 3),word (z.drop 3)]
    have eq : (fun i => appendOnes (Z i) 3) = ![word x,word y,word z] := by
      funext i
      fin_cases i
      · exact (trim ha).symm
      · exact (trim hb).symm
      · exact (trim hc).symm
    have w (i : Fin 3) : wt (Z i) = ![1,2,2] i := by
      fin_cases i
      · change wt (word (x.drop 3)) = 1
        rw [word_wt,List.length_drop,a]
      · change wt (word (y.drop 3)) = 2
        rw [word_wt,List.length_drop,b]
      · change wt (word (z.drop 3)) = 2
        rw [word_wt,List.length_drop,c]
    have lo (i : Fin 3) : wt (Z i) ≤ 2 := by rw [w]; fin_cases i <;> decide
    have good : Sharp.IsUnitFamily Z := by
      apply (unit_iff_blocks _).mpr
      refine ⟨fun i => Nat.lt_succ_of_le (lo i),?_⟩
      rw [← lift_minor lo 3,eq,oriented,neg_sq]
      change minor 5 (word x) (word y) (word z) ^ 2 = 1
      rw [u,one_pow]
    have h : codes Z ∈ fiber ![1,2,2] := ⟨Z,good,w,rfl⟩
    rw [← low_eq] at h
    obtain ⟨W,hw,hwz⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    refine List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨fun i => appendOnes (W i) 3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨W,hw,rfl⟩)),?_⟩)
    have map (T : Fin 3 → ℕ) :
        codes (fun i => appendOnes (T i) 3) = (codes T).image (fun v => appendOnes v 3) := by
      simp [codes,image_image,Function.comp_def]
    rw [map,hwz,← map,eq,three]
    rfl
  · rcases special with ⟨i,⟨j,k|k⟩|⟨j,k|k⟩⟩ <;> rw [i,j,k] <;> decide +kernel

theorem eight_only (checked : checkedMix = true) (Y : Fin 3 → ℕ)
    (wtY : ∀ i, wt (Y i) = ![4,5,5] i) (det : (Tiles.diagonal 3 Y).det^2 = 1) :
    codes Y ∈ pool eightRows := by
  rw [three]
  rw [oriented,neg_sq,sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at det
  rcases det with ⟨h,_⟩|⟨h,_⟩
  · exact signed_mix checked (wtY 0) (wtY 1) (wtY 2) h
  · have eq : minor 5 (Y 0) (Y 2) (Y 1) = -minor 5 (Y 0) (Y 1) (Y 2) := by
      unfold minor vol pos neg
      push_cast
      ring
    rw [show ({Y 0,Y 1,Y 2} : Finset ℕ) = {Y 0,Y 2,Y 1} by
      ext; simp only [mem_insert,mem_singleton,or_comm]]
    apply signed_mix checked (wtY 0) (wtY 2) (wtY 1)
    rw [eq,h,neg_neg]

theorem eight_valid : ∀ Y ∈ eightRows, (∀ i, wt (Y i) = ![4,5,5] i) ∧
    (Tiles.diagonal 3 Y).det^2 = 1 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

end Window
end WordBases
