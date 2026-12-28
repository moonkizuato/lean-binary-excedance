module
public import WordBases.NineNodes

/-! Completeness of the finite obstruction test at arbitrary offsets. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Nine
open SequenceProofs RisingRows Finset
open Eight (profile feasible)
variable {m : ℕ}

private theorem block_list (tag : Fin 8 → Node) (inj : Function.Injective tag)
    (inc : ∀ i, tag i ∈ pool) (lvl : ∀ i, (tag i).1=profile i)
    (h k : ℕ) (L : List Node) (nd : L.Nodup)
    (cnt : (univ.filter (fun i => profile i=h)).card=k)
    (cover : ∀ a ∈ pool, a.1=h → a ∈ L) :
    ∃ l ∈ L.sublistsLen k, l.toFinset = (univ.image tag).filter (fun x => x.1=h) := by
  let l := L.filter fun x => decide (x ∈ univ.image tag ∧ x.1=h)
  have hl : l.toFinset = (univ.image tag).filter (fun x => x.1=h) := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
    refine ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp z.1
    exact cover _ (inc i) z.2
  refine ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,hl⟩
  rw [← List.toFinset_card_of_nodup (nd.filter _ : l.Nodup),hl,filter_image,
    card_image_of_injective _ inj]
  simpa only [lvl] using cnt

def decode (m : ℕ) (L : List Node) := L.toFinset.image (readNode m)

set_option maxHeartbeats 4000000 in
theorem retained {S : Finset ℕ} (h : S ∈ single m profile) :
    S ∈ (kept.map (decode m)).toFinset := by
  obtain ⟨⟨W,d,w,rfl⟩,small⟩ := h
  obtain ⟨tag,inj,inc,lvl,word,data,unit⟩ := all_tags d w small
  have p := block_list tag inj inc lvl
  obtain ⟨a,ha,ea⟩ := p 1 1 lights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b,hb,eb⟩ := p 4 3 middle (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c,hc,ec⟩ := p 7 4 heavy (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : (a++b++c).toFinset = univ.image tag := by
    rw [List.toFinset_append,List.toFinset_append,ea,eb,ec]
    ext x
    simp only [mem_union,mem_filter]
    refine ⟨fun h => by tauto, fun hx => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have u := mem_image_of_mem tag (mem_univ i)
    rw [lvl]
    rcases group i with v|v|v
    · exact .inl (.inl ⟨u,v⟩)
    · exact .inl (.inr ⟨u,v⟩)
    exact .inr ⟨u,v⟩
  have sub (i) : tag i ∈ a++b++c := by
    rw [← List.mem_toFinset,eq]
    exact mem_image_of_mem _ (mem_univ _)
  have pc : c ∈ useful := by
    refine List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr (clear unit inc data ?_)⟩
    intro i
    have q := sub i
    simp only [List.mem_append] at q ⊢
    rcases q with (x|x)|x
    · exact .inl (.inl ((List.mem_sublistsLen.mp ha).1.subset x))
    · exact .inl (.inr ((List.mem_sublistsLen.mp hb).1.subset x))
    exact .inr x
  have g : a++b++c ∈ kept := by
    exact List.mem_flatMap.mpr ⟨c,pc,List.mem_flatMap.mpr ⟨a,ha,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨b,hb,rfl⟩,beq_iff_eq.mpr (clear unit inc data sub)⟩⟩⟩
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨_,g,?_⟩
  rw [decode,eq,image_image,codes,show W=readNode m ∘ tag by exact funext word]

theorem upper (m : ℕ) : (single m profile).ncard ≤ 9 := by
  have sub : single m profile ⊆ ↑(kept.map (decode m)).toFinset := fun _ h => retained h
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  apply (List.toFinset_card_le _).trans
  rw [List.length_map,survivor_count]

end WordBases.Pieces.WindowPoly.Nine
