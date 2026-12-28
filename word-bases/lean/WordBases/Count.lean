module
public import WordBases.Transfer
public import Mathlib.Data.Fin.Tuple.Sort

/-! The equal-weight count in the original language of word sets.
The four-word conclusion isolates one explicit finite Boolean hypothesis. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows
namespace Large

private theorem split {x n : ℕ} (h : wt x = n+1) :
    ∃ b y, x = 2^b * (2*y+1) ∧ wt y = n := by
  have hn : x ≠ 0 := by intro e; rw [e,wt_zero] at h; omega
  obtain ⟨b,_,⟨y,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [wt_shift,wt_odd] at h
  exact ⟨b,y,rfl,by omega⟩

theorem three_ones {x : ℕ} (h : wt x = 3) : ∃ g, x = code g := by
  obtain ⟨c,y,rfl,hy⟩ := split h
  obtain ⟨b,z,rfl,hz⟩ := split hy
  obtain ⟨j,rfl⟩ := light hz.le
  cases j with
  | zero => simp [powCode] at hz
  | succ a => exact ⟨(a,b,c),rfl⟩

theorem codes_permuted {m : ℕ} (X : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    codes (X ∘ σ) = codes X := by
  rw [codes,codes,← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]

theorem block_permuted {m : ℕ} (X : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (blockMatrix (X ∘ σ)).det ^ 2 = (blockMatrix X).det ^ 2 := by
  change ((blockMatrix X).submatrix σ id).det ^ 2 = _
  rw [Matrix.det_permute,mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> simp

theorem ordered_words (W : Fin 4 → ℕ) (hw : ∀ i, wt (W i) = 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b c d : Triple), W ∘ σ = words a b c d ∧
      key (support a) ≤ key (support b) ∧ key (support b) ≤ key (support c) ∧
      key (support c) ≤ key (support d) := by
  choose g hg using fun i => three_ones (hw i)
  let f (i : Fin 4) := key (support (g i))
  let σ := Tuple.sort f
  have hs := Tuple.monotone_sort f
  refine ⟨σ,g (σ 0),g (σ 1),g (σ 2),g (σ 3),?_,
    hs (by decide : (0:Fin 4) ≤ 1),hs (by decide : (1:Fin 4) ≤ 2),hs (by decide : (2:Fin 4) ≤ 3)⟩
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with e|e|e|e <;> subst i <;> exact hg _

end Large
open Large

def level4Sets : Finset (Finset ℕ) := (level4.map (fun q => codes (family4 q))).toFinset

theorem level4Sets_card : level4Sets.card = 21 := by
  rw [level4Sets,List.toFinset_card_of_nodup level4_count.2,List.length_map,level4_count.1]

theorem level4Sets_subset : (↑level4Sets : Set (Finset ℕ)) ⊆ uniformBases 4 := by
  intro S h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show S ∈ level4Sets from h))
  exact level4_basis hq

theorem level4_exact (checked : finiteCheck = true) :
    uniformBases 4 = (↑level4Sets : Set (Finset ℕ)) := by
  apply Set.Subset.antisymm _ level4Sets_subset
  rintro S ⟨W,h,hw,rfl⟩
  obtain ⟨σ,a,b,c,d,eq,l,m,r⟩ := ordered_words W hw
  have hu := (unit_iff_blocks W).mp h
  have e := (block_permuted W σ).trans hu.2
  rw [eq,geometric] at e
  obtain ⟨t,ht,he⟩ := finish_census checked (begin_census l m r e)
  change codes W ∈ level4Sets
  rw [← codes_permuted W σ,eq,he]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem uniform_four (checked : finiteCheck = true) : (uniformBases 4).ncard = 21 := by
  rw [level4_exact checked,Set.ncard_coe_finset,level4Sets_card]

end WordBases
