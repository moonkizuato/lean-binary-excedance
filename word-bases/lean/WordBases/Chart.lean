module
public import WordBases.ExactSix

/-! Two complete six-word catalogues, with every cumulative length count.
The threshold of eleven bits is both necessary and sufficient. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Finset Multiplicity
open scoped ENat

def lowRows : List (Fin 3 → ℕ) :=
  [![2,5,3],![2,6,3],![1,3,6],![2,5,6],![4,5,6],![2,3,12]]
def levelRows : List (Fin 3 → ℕ) :=
  [![6,5,3],![6,10,3],![5,6,10],![9,12,10],![5,6,20],![9,48,10],![9,12,136]]

def pool (ws : List (Fin 3 → ℕ)) : Finset (Finset ℕ) :=
  (ws.map codes).toFinset

private theorem contained (ws : List (Fin 3 → ℕ)) (b : Fin 3 → ℕ)
    (h : ∀ X ∈ ws, (∀ i, wt (X i) < 3) ∧ (blockMatrix X).det ^ 2 = 1 ∧
      ∀ i, wt (X i) = b i) : ↑(pool ws) ⊆ fiber b := by
  intro S hs
  obtain ⟨X,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  obtain ⟨lo,d,w⟩ := h X hx
  exact ⟨X,(unit_iff_blocks _).mpr ⟨lo,d⟩,w,rfl⟩

theorem low_eq : (↑(pool lowRows) : Set (Finset ℕ)) = fiber ![1,2,2] := by
  apply (finite_toSet _).eq_of_subset_of_encard_le
  · apply contained
    simp only [Matrix.det_fin_three]
    decide +kernel
  · rw [six_exact,Set.encard_coe_eq_coe_finsetCard,
      show (pool lowRows).card = 6 by decide +kernel]
    norm_num

private theorem common : fiber ![2,2,2] = uniformBases 3 := by
  have t : (![2,2,2] : Fin 3 → ℕ) = (fun _ => 3-1) := by
    funext i
    fin_cases i <;> rfl
  rw [t]
  rfl

theorem level_eq : (↑(pool levelRows) : Set (Finset ℕ)) = uniformBases 3 := by
  have fin : (uniformBases 3).Finite := Set.finite_of_ncard_ne_zero (by rw [uniform_three]; decide)
  apply (finite_toSet _).eq_of_subset_of_encard_le
  · rw [← common]
    apply contained
    simp only [Matrix.det_fin_three]
    decide +kernel
  · rw [← fin.cast_ncard_eq,uniform_three,Set.encard_coe_eq_coe_finsetCard,
      show (pool levelRows).card = 7 by decide +kernel]

def allPairs (ws : List (Fin 3 → ℕ)) : Finset (Finset ℕ) :=
  ((pool ws) ×ˢ (pool levelRows)).image (glue 3)

theorem sets42 (checked : cleared = true) :
    fiber ![1,2,2,5,5,5] = ↑(allPairs lowRows) := by
  have e : attachThree ![1,2,2] = ![1,2,2,5,5,5] := by
    funext i
    fin_cases i <;> rfl
  rw [← e,decomposition checked (by decide) (by decide),allPairs,coe_image,coe_product,
    low_eq,level_eq]

theorem sets49 (checked : cleared = true) :
    fiber ![2,2,2,5,5,5] = ↑(allPairs levelRows) := by
  have e : attachThree ![2,2,2] = ![2,2,2,5,5,5] := by
    funext i
    fin_cases i <;> rfl
  rw [← e,decomposition checked (by decide) (by decide),allPairs,coe_image,coe_product,
    common,level_eq]

def below (xs : Finset (Finset ℕ)) (L : ℕ) :=
  (xs.filter fun S => ∀ a ∈ S, a < 2^L).card

theorem cutCount {b : Fin 6 → ℕ} {xs : Finset (Finset ℕ)}
    (e : fiber b = ↑xs) (L : ℕ) :
    (limited b L).ncard = below xs L := by
  have h : limited b L = ↑(xs.filter fun S => ∀ a ∈ S, a < 2^L) := by
    ext S
    simp only [limited,e,Set.mem_ofPred_eq,mem_coe,mem_filter]
  rw [h,Set.ncard_coe_finset]
  rfl

def tally42 (L : ℕ) : ℕ :=
  if L<6 then 0 else if L=6 then 6 else if L=7 then 24 else
  if L=8 then 30 else if L≤10 then 36 else 42

def tally49 (L : ℕ) : ℕ :=
  if L<6 then 0 else if L=6 then 6 else if L=7 then 24 else
  if L=8 then 35 else if L≤10 then 42 else 49

set_option maxHeartbeats 4000000 in
private theorem audit : ∀ L : Fin 12,
    below (allPairs lowRows) L.val = tally42 L.val ∧
    below (allPairs levelRows) L.val = tally49 L.val := by decide +kernel

theorem stabilize (xs : Finset (Finset ℕ)) (L : ℕ) (h : 11 ≤ L)
    (ok : ∀ S ∈ xs, ∀ x ∈ S, x < 2^11) :
    below xs L = below xs 11 := by
  have bound (S) (hs : S ∈ xs) (x) (hx : x ∈ S) : x < 2^L :=
    lt_of_lt_of_le (ok _ hs _ hx) (Nat.pow_le_pow_right (by decide) h)
  rw [below,below,filter_true_of_mem bound,filter_true_of_mem ok]

theorem all_lengths (checked : cleared = true) (L : ℕ) :
    (limited ![1,2,2,5,5,5] L).ncard = tally42 L ∧
    (limited ![2,2,2,5,5,5] L).ncard = tally49 L := by
  rw [cutCount (sets42 checked),cutCount (sets49 checked)]
  by_cases h : L < 12
  · exact audit ⟨L,h⟩
  have a : tally42 L = tally42 11 := by unfold tally42; split_ifs <;> omega
  have b : tally49 L = tally49 11 := by unfold tally49; split_ifs <;> omega
  rw [stabilize _ L (by omega) (by decide +kernel),stabilize _ L (by omega) (by decide +kernel),a,b]
  exact audit ⟨11,by decide⟩

end Window
end WordBases
