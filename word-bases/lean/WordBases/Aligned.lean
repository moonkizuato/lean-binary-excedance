module
public import WordBases.Allotment

/-! The exact number of unordered bases with distinct final runs for a
prescribed sorted profile, including repeated entries. -/
@[expose] public section
namespace WordBases
namespace Allotment
open SequenceProofs RisingRows Finset Runs
variable {m : ℕ} {b : Fin m → Fin m}

private abbrev Marked (b : Fin m → Fin m) :=
  {X : Fin m → ℕ // Sharp.IsUnitFamily X ∧ (∀ i, wt (X i) = (b i).val) ∧
    Function.Injective (trail ∘ X)}

private theorem permute {X : Fin m → ℕ} (u : Sharp.IsUnitFamily X) (σ : Equiv.Perm (Fin m)) :
    Sharp.IsUnitFamily (X ∘ σ) := by
  rw [unit_iff_blocks,Large.block_permuted]
  exact ⟨fun _ => u.1 _,((unit_iff_blocks _).mp u).2⟩

private def readRuns (X : Marked b) : Placement b :=
  ⟨fun i => ⟨trail (X.val i),lt_of_le_of_lt (trail_le _) (X.property.1.1 i)⟩,
    fun {_ _} e => X.property.2.2 (congrArg Fin.val e),
    fun i => (trail_le _).trans (X.property.2.1 i).le⟩

private noncomputable def order (p : Placement b) :=
  Equiv.ofBijective p.val (Finite.injective_iff_bijective.mp p.property.1)

private theorem sort_bound (p : Placement b) (i : Fin m) :
    i.val ≤ (b ((order p).symm i)).val ∧ (b ((order p).symm i)).val < m := by
  have t : order p ((order p).symm i) ≤ b ((order p).symm i) := p.property.2 _
  rw [Equiv.apply_symm_apply] at t
  exact ⟨t,(b _).isLt⟩

private theorem read_injective : Function.Injective (readRuns (b:=b)) := by
  intro X Y e
  let p := readRuns X
  let σ := (order p).symm
  let c (j : Fin m) := (b (σ j)).val
  obtain ⟨U,_,un⟩ := profile_unique c (sort_bound p)
  have ex : X.val ∘ σ = U :=
    un _ ⟨permute X.property.1 σ,fun j =>
        congrArg Fin.val ((order p).apply_symm_apply j),fun j => X.property.2.1 (σ j)⟩
  have ey : Y.val ∘ σ = U := by
    refine un _ ⟨permute Y.property.1 σ,?_,fun j => Y.property.2.1 (σ j)⟩
    intro j
    change ((readRuns Y).val (σ j)).val = _
    rw [← e]
    exact congrArg Fin.val ((order p).apply_symm_apply j)
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact congrFun (ex.trans ey.symm) j

private theorem read_surjective : Function.Surjective (readRuns (b:=b)) := by
  intro p
  let σ := order p
  let c (j : Fin m) := (b (σ.symm j)).val
  obtain ⟨U,⟨u,t,w⟩,_⟩ := profile_unique c (sort_bound p)
  have same (i : Fin m) : wt ((U ∘ σ) i) = (b i).val := by
    rw [Function.comp_apply,w]
    unfold c
    rw [Equiv.symm_apply_apply]
  have inj : Function.Injective (trail ∘ (U ∘ σ)) := by
    intro i j h
    change trail (U (σ i)) = trail (U (σ j)) at h
    rw [t,t] at h
    exact σ.injective (Fin.ext h)
  refine ⟨⟨U ∘ σ,permute u σ,same,inj⟩,Subtype.ext ?_⟩
  funext i
  exact Fin.ext (t (σ i))

private def pool (b : Fin m → Fin m) :=
  Set.range (fun X : Marked b => codes X.val)

private theorem marked_eq :
    pool b = distinct m ∩ Multiplicity.fiber (fun i => (b i).val) := by
  ext S
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨⟨X.val,X.property.1,X.property.2.2,rfl⟩,⟨X.val,X.property.1,X.property.2.1,rfl⟩⟩
  · rintro ⟨⟨X,_,d,rfl⟩,⟨Y,v,w,e⟩⟩
    have inj : Function.Injective Y := by
      intro i j h
      by_contra ne
      have t : (blockMatrix Y).det = 0 := by
        apply Matrix.det_zero_of_row_eq ne
        funext a
        simp [blockMatrix,h]
      have q := ((unit_iff_blocks Y).mp v).2
      rw [t] at q
      norm_num at q
    have get (i : Fin m) : ∃ j, X j = Y i := by
      have mem : Y i ∈ codes X := by rw [e];exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_image.mp mem
      exact ⟨j,hj⟩
    refine ⟨⟨Y,v,w,?_⟩,e.symm⟩
    intro i j same
    obtain ⟨r,hr⟩ := get i
    obtain ⟨s,hs⟩ := get j
    apply inj
    change trail (Y i) = trail (Y j) at same
    rw [← hr,← hs] at same ⊢
    exact congrArg X (d same)

private noncomputable def representative (s : ↥(pool b)) : Marked b :=
  Classical.choose s.property

private theorem representative_eq (s : ↥(pool b)) : codes (representative s).val = s.val :=
  Classical.choose_spec s.property

private theorem mark_inj (X : Marked b) : Function.Injective X.val :=
  fun _ _ e => X.property.2.2 (congrArg trail e)

private noncomputable def reorder (p : ↥(pool b) × Stabilizer b) : Marked b :=
  let X := representative p.1
  let σ := p.2.val
  ⟨X.val ∘ σ,permute X.property.1 σ,fun i =>
    (X.property.2.1 (σ i)).trans (congrArg Fin.val (p.2.property i)),X.property.2.2.comp σ.injective⟩

private theorem recover (s : ↥(pool b)) (t : Stabilizer b) :
    codes (reorder (s,t)).val = s.val := by
  change codes ((representative s).val ∘ t.val) = _
  rw [Large.codes_permuted,representative_eq]

private theorem reorder_bijective : Function.Bijective (reorder (b:=b)) := by
  constructor
  · rintro ⟨s,p⟩ ⟨t,q⟩ h
    have st : s=t := by
      apply Subtype.ext
      rw [← recover s p,h,recover]
    subst t
    have same : p=q := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply mark_inj (representative s)
      exact congrArg (fun U : Marked b => U.val i) h
    rw [same]
  · intro Y
    let s : ↥(pool b) := ⟨codes Y.val,Y,rfl⟩
    let X := representative s
    have eq : codes X.val = codes Y.val := representative_eq s
    have matchRow (i : Fin m) : ∃ j, X.val j=Y.val i := by
      have mem : Y.val i ∈ codes X.val := by rw [eq];exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,e⟩ := mem_image.mp mem
      exact ⟨j,e⟩
    choose f hf using matchRow
    have inj : Function.Injective f :=
      fun i j h => mark_inj Y ((hf i).symm.trans ((congrArg X.val h).trans (hf j)))
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    have wb (i : Fin m) : b (σ i)=b i := by
      apply Fin.ext
      change (b (f i)).val = (b i).val
      rw [← X.property.2.1,hf,Y.property.2.1]
    exact ⟨⟨s,σ,wb⟩,Subtype.ext (funext hf)⟩

/-- The labeled count splits into the unordered count times the number of
permutations of identical weights. This gives exact divisibility. -/
theorem labeled_count (b : Fin m → Fin m) (h : Monotone b) :
    (distinct m ∩ Multiplicity.fiber (fun i => (b i).val)).ncard *
        (∏ j, (#{i | b i=j}).factorial) = ∏ i, ((b i).val+1-i.val) := by
  rw [← marked_eq,← stabilizer_count,← placement_count b h]
  change Nat.card (↥(pool b)) * Nat.card (Stabilizer b) = Nat.card (Placement b)
  rw [← Nat.card_prod,Nat.card_congr (Equiv.ofBijective reorder reorder_bijective)]
  exact Nat.card_congr (Equiv.ofBijective readRuns ⟨read_injective,read_surjective⟩)

/-- The exact multiplicity among bases with distinct final runs, counted
after forgetting all row labels. -/
theorem aligned_count {a : Fin m → ℕ} (h : a ∈ Profiles.actual m) :
    (distinct m ∩ Multiplicity.fiber a).ncard =
      (∏ i, (a i+1-i.val)) / (∏ j : Fin m, (#{i | a i=j.val}).factorial) := by
  have ok : a ∈ Profiles.allowed m := Profiles.actual_eq m ▸ h
  let b (i : Fin m) : Fin m := ⟨a i,(ok.2 i).2⟩
  have mono : Monotone b := fun {_ _} hi => h.1 hi
  have eq (i j : Fin m) : b i=j ↔ a i=j.val := Fin.ext_iff
  have t := labeled_count b mono
  simp only [eq] at t
  let D := ∏ j : Fin m, (#{i | a i=j.val}).factorial
  have pos : 0 < D := prod_pos (fun _ _ => Nat.factorial_pos _)
  change (distinct m ∩ Multiplicity.fiber a).ncard * D = ∏ i, (a i+1-i.val) at t
  rw [← t,Nat.mul_div_cancel _ pos]

end Allotment
end WordBases
