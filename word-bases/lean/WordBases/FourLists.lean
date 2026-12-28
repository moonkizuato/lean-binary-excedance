module
public import WordBases.Eight

/-! Two more complete six-word catalogues and their length counts. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Finset Multiplicity
open scoped ENat

def pairRows (ws : List (Fin 3 → ℕ)) :=
  ((pool ws) ×ˢ (pool eightRows)).image (fun p => p.1 ∪ p.2)

private theorem union_eq (X Y : Fin 3 → ℕ) :
    codes X ∪ codes Y = codes (Fin.append X Y) := by
  ext x
  simp only [codes,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ i⟩
    · exact ⟨_,Fin.append_right _ _ i⟩
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,(Fin.append_left X Y i).symm⟩
    | right i => exact Or.inr ⟨i,(Fin.append_right X Y i).symm⟩

private theorem classify (checked : checkedMix = true) {b : Fin 3 → ℕ}
    (small : ∀ i, b i < 3) {ws : List (Fin 3 → ℕ)}
    (set : (↑(pool ws) : Set (Finset ℕ)) = fiber b) :
    fiber (Fin.append b ![4,5,5]) = ↑(pairRows ws) := by
  ext S
  rw [mem_coe,pairRows,mem_image]
  constructor
  · rintro ⟨W,u,w,rfl⟩
    let X (i : Fin 3) := W (i.castAdd 3)
    let Y (i : Fin 3) := W (Fin.natAdd 3 i)
    have eq : Fin.append X Y = W := Fin.append_castAdd_natAdd
    have x (i : Fin 3) : wt (X i) = b i := by unfold X; rw [w,Fin.append_left]
    have y (i : Fin 3) : wt (Y i) = ![4,5,5] i := by unfold Y; rw [w,Fin.append_right]
    have lo (i : Fin 3) : wt (X i) < 3 := (x i).trans_lt (small i)
    have hi (i : Fin 3) : wt (Y i) < 3+3 := by rw [y]; fin_cases i <;> decide
    obtain ⟨a,d⟩ := (Tiles.append_unit X Y lo hi).mp (show Sharp.IsUnitFamily (Fin.append X Y)
      from eq.symm ▸ u)
    have mem : codes X ∈ fiber b := ⟨_,a,x,rfl⟩
    rw [← set] at mem
    exact ⟨(codes X,codes Y),mem_product.mpr ⟨mem,eight_only checked Y y d⟩,
      (union_eq X Y).trans (congrArg codes eq)⟩
  · rintro ⟨⟨A,B⟩,ab,rfl⟩
    obtain ⟨a,d⟩ := mem_product.mp ab
    have mem : A ∈ fiber b := by rw [← set]; exact a
    obtain ⟨X,u,x,rfl⟩ := mem
    change B ∈ pool eightRows at d
    obtain ⟨Y,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp d)
    obtain ⟨y,t⟩ := eight_valid Y m
    have hi (i : Fin 3) : wt (Y i) < 3+3 := by rw [y]; fin_cases i <;> decide
    refine ⟨Fin.append X Y,(Tiles.append_unit X Y u.1 hi).mpr ⟨u,t⟩,?_,union_eq _ _⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left,x]
    | right i => rw [Fin.append_right,Fin.append_right,y]

theorem sets48 (checked : checkedMix = true) :
    fiber ![1,2,2,4,5,5] = ↑(pairRows lowRows) := by
  have eq : Fin.append ![1,2,2] ![4,5,5] = ![1,2,2,4,5,5] := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact classify checked (by decide) low_eq

theorem sets56 (checked : checkedMix = true) :
    fiber ![2,2,2,4,5,5] = ↑(pairRows levelRows) := by
  have eq : Fin.append ![2,2,2] ![4,5,5] = ![2,2,2,4,5,5] := by
    funext i
    fin_cases i <;> rfl
  have e : fiber ![2,2,2] = uniformBases 3 := by
    have t : (![2,2,2] : Fin 3 → ℕ) = (fun _ => 3-1) := by
      funext i
      fin_cases i <;> rfl
    rw [t]; rfl
  rw [← eq]
  exact classify checked (by decide) (level_eq.trans e.symm)

theorem forty_eight_exact (checked : checkedMix = true) :
    (fiber ![1,2,2,4,5,5]).encard = 48 := by
  rw [sets48 checked,Set.encard_coe_eq_coe_finsetCard,
    show (pairRows lowRows).card = 48 by decide +kernel]
  norm_num

theorem fifty_six_exact (checked : checkedMix = true) :
    (fiber ![2,2,2,4,5,5]).encard = 56 := by
  rw [sets56 checked,Set.encard_coe_eq_coe_finsetCard,
    show (pairRows levelRows).card = 56 by decide +kernel]
  norm_num

def tally48 (L : ℕ) : ℕ :=
  if L<6 then 0 else if L=6 then 30 else if L=7 then 42 else 48

def tally56 (L : ℕ) : ℕ :=
  if L<6 then 0 else if L=6 then 30 else if L=7 then 42 else 56

set_option maxHeartbeats 4000000 in
private theorem verify_lengths : ∀ L : Fin 12,
    below (pairRows lowRows) L.val = tally48 L.val ∧
    below (pairRows levelRows) L.val = tally56 L.val := by decide +kernel

theorem mixed_lengths (checked : checkedMix = true) (L : ℕ) :
    (limited ![1,2,2,4,5,5] L).ncard = tally48 L ∧
    (limited ![2,2,2,4,5,5] L).ncard = tally56 L := by
  rw [cutCount (sets48 checked),cutCount (sets56 checked)]
  by_cases h : L < 12
  · exact verify_lengths ⟨L,h⟩
  have a : tally48 L = tally48 11 := by unfold tally48; split_ifs <;> omega
  have b : tally56 L = tally56 11 := by unfold tally56; split_ifs <;> omega
  rw [stabilize _ L (by omega) (by decide +kernel),stabilize _ L (by omega) (by decide +kernel),a,b]
  exact verify_lengths ⟨11,by decide⟩

end Window
end WordBases
