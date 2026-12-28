module
public import WordBases.EdgeList

/-! Exact formulas for one lighter row. Beyond twice the length of the
light node range only the main diagonal of the parameter set remains. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

def pairs (h d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (h+1)).image (fun w => (w,d+w)) ∪
    ((Icc (d+1) (h+1)).image (fun w => (w,w)) ∪
     (Icc (d+1) (h+1)).image (fun w => (w,d)))

theorem mem_pairs (pos : 0<d) (hd : h+d=n) :
    (w,u) ∈ pairs h d ↔ w ∈ Icc 1 (h+1) ∧ u ∈ Icc 1 (n+1) ∧ Hit d w u := by
  simp [pairs,Hit,eq_comm (b:=u)]
  omega

private theorem pair_image (S : Finset ℕ) (v : ℕ → ℕ) :
    (S.image (fun i => (i,v i))).card=S.card :=
  card_image_of_injective S (fun _ _ e => congrArg Prod.fst e)

theorem pairs_card (h : ℕ) (pos : 0<d) :
    (pairs h d).card=h+1+2*(h+1-d) := by
  unfold pairs
  rw [card_union_of_disjoint,card_union_of_disjoint,pair_image,pair_image,pair_image,
      Nat.card_Icc,Nat.card_Icc]
  · omega
  · rw [disjoint_left]
    rintro ⟨a,b⟩
    simp
    omega
  rw [disjoint_left]
  rintro ⟨a,b⟩
  simp
  omega

theorem solution_list (pos : 0<d) (hd : h+d=n) :
    single 0 (profile n h) = ↑((pairs h d).image (basis n h)) := by
  ext S
  constructor
  · intro good
    obtain ⟨w,a,u,b,key,rfl⟩ := complete pos hd good
    exact mem_image.mpr ⟨(w,u),(mem_pairs pos hd).mpr ⟨a,b,key⟩,rfl⟩
  intro good
  obtain ⟨⟨w,u⟩,p,rfl⟩ := mem_image.mp good
  obtain ⟨a,b,key⟩ := (mem_pairs pos hd).mp p
  exact realize pos hd a b key

theorem solution_count (pos : 0<d) (hd : h+d=n) :
    (single 0 (profile n h)).ncard = h+1+2*(h+1-d) := by
  rw [solution_list pos hd,Set.ncard_coe_finset,Finset.card_image_of_injOn,pairs_card _ pos]
  rintro ⟨w,u⟩ p ⟨x,v⟩ q e
  obtain ⟨a,c,_⟩ := (mem_pairs pos hd).mp p
  have b := ((mem_pairs pos hd).mp q).1
  exact basis_inj (by omega) a b c e

theorem initial (lt : h<n) :
    (single 0 (profile n h)).ncard = h+1+2*(2*(h+1)-(n+1)) := by
  rw [solution_count (show 0<n-h by omega) (show h+(n-h)=n by omega)]
  omega

theorem sharp_onset (lt : h<n) :
    (single 0 (profile n h)).ncard=h+1 ↔ 2*(h+1)≤n+1 := by
  rw [initial lt]
  omega

/-- These initial solutions remain distinct at every offset. -/
theorem everywhere_lower (lt : h<n) (m : ℕ) :
    h+1+2*(2*(h+1)-(n+1)) ≤ (single m (profile n h)).ncard := by
  rw [← initial lt]
  apply zero_le_offset
  intro i
  cases i using Fin.cases <;> simp only [profile,Fin.cons_zero,Fin.cons_succ] <;> omega

end WordBases.Pieces.WindowPoly.Edge
