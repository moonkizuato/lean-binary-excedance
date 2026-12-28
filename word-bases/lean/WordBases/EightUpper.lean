module
public import WordBases.EightCover
public import WordBases.EqualLetters

/-! Recover a sorted candidate list from an arbitrary witness. No choice
of ordering within a weight class is needed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Eight
open SequenceProofs RisingRows Finset

private theorem group_list (W : Fin 8 → ℕ) (inject : Function.Injective W)
    (w : ∀ i, wt (W i)=raised 0 profile i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1))
    (a k : ℕ) (L : List ℕ) (nd : L.Nodup)
    (cnt : (univ.filter (fun i => profile i=a)).card=k)
    (coverage : ∀ j : Fin (a+1), letter j.val (a-j.val) ∈ L) :
    ∃ l ∈ L.sublistsLen k, l.toFinset = (codes W).filter (fun x => wt x=a) := by
  let l := L.filter fun x => decide (x ∈ codes W ∧ wt x=a)
  have hl : l.toFinset = (codes W).filter (fun x => wt x=a) := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨j,hj,eq⟩ := small_letter (small x h.1)
    rw [h.2] at hj eq
    rw [eq]
    exact coverage ⟨j,by omega⟩
  refine ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,hl⟩
  rw [← List.toFinset_card_of_nodup (nd.filter _ : l.Nodup),hl,codes,filter_image,
    card_image_of_injective _ inject]
  simpa only [w,raised,Nat.zero_add] using cnt

set_option maxHeartbeats 6000000 in
theorem retained {S : Finset ℕ} (h : S ∈ single 0 profile) :
    S ∈ (kept.map List.toFinset).toFinset := by
  obtain ⟨⟨W,d,w,rfl⟩,small⟩ := h
  have p := group_list W (unit_rows_injective d) w small
  obtain ⟨a,ha,ea⟩ := p 1 1 lights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b,hb,eb⟩ := p 4 3 middle (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c,hc,ec⟩ := p 7 4 heavy (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : (a++b++c).toFinset = codes W := by
    rw [List.toFinset_append,List.toFinset_append,ea,eb,ec]
    ext x
    simp only [mem_union,mem_filter]
    refine ⟨fun h => by tauto, fun hx => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have u := mem_image_of_mem W (mem_univ i)
    have q : ∀ j, profile j = 1 ∨ profile j = 4 ∨ profile j = 7 := by decide +kernel
    rw [w,raised,Nat.zero_add]
    rcases q i with v|v|v
    · exact .inl (.inl ⟨u,v⟩)
    · exact .inl (.inr ⟨u,v⟩)
    exact .inr ⟨u,v⟩
  have mem : a++b++c ∈ raw :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (clear W d _ (raw_pool _ mem) eq)⟩,eq⟩

theorem upper : (single 0 profile).ncard ≤ 8 := by
  have sub : single 0 profile ⊆ ↑(kept.map List.toFinset).toFinset := fun _ h => retained h
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  apply (List.toFinset_card_le _).trans
  rw [List.length_map,survivor_count]

end WordBases.Pieces.WindowPoly.Eight
