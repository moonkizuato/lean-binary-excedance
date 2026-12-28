module
public import WordBases.PathWords

/-! Unused cuts encode the complement of the light nodes. Both node sets
can be recovered from the unordered word set by reading the two weights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {e : Fin q → ℕ} {t : Fin k → ℕ} {y : Fin (k+1) → ℕ} {a : ℕ}

def missing (n : ℕ) (t : Fin k → ℕ) := Icc 1 n \ univ.image t

theorem Bounded.sub {v : Fin k → ℕ} (h : Bounded n v) : univ.image v ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h i

theorem missing_card (h : Bounded n t) (s : Function.Injective t) :
    #(missing n t)=n-k := by
  rw [missing,card_sdiff_of_subset h.sub,card_image_of_injective _ s,
    card_univ,Fintype.card_fin,Nat.card_Icc]
  omega

theorem split_of_cuts (h : Bounded (q+k) t) (s : Function.Injective t) :
    ∃ e : Fin q → ℕ, Split e t := by
  have eq : #(missing (q+k) t)=q := by rw [missing_card h s];omega
  let v := (missing (q+k) t).orderEmbOfFin eq
  have mem (i) := mem_sdiff.mp ((missing (q+k) t).orderEmbOfFin_mem eq i)
  refine ⟨v,fun i => (mem i).1,h,v.injective,s,?_⟩
  intro i j he
  exact (mem i).2 (he.symm ▸ mem_image_of_mem t (mem_univ j))

theorem split_of_edges (h : Bounded (q+k) e) (s : Function.Injective e) :
    ∃ t : Fin k → ℕ, Split e t ∧ StrictMono t := by
  have eq : #(missing (q+k) e)=k := by rw [missing_card h s];omega
  let v := (missing (q+k) e).orderEmbOfFin eq
  have mem (i) := mem_sdiff.mp ((missing (q+k) e).orderEmbOfFin_mem eq i)
  refine ⟨v,⟨h,fun i => (mem i).1,s,v.injective,?_⟩,v.strictMono⟩
  intro i j he
  exact (mem j).2 (he ▸ mem_image_of_mem e (mem_univ i))

theorem Split.cover (s : Split e t) : univ.image e=missing (q+k) t := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨s.edge i,?_⟩
    intro h
    obtain ⟨j,_,u⟩ := mem_image.mp h
    exact s.away i j u.symm
  rw [card_image_of_injective _ s.einj,card_univ,Fintype.card_fin,
    missing_card s.cut s.tinj]
  omega

def make (q : ℕ) (y : Fin (k+1) → ℕ) (t : Fin k → ℕ) :=
  (missing (q+k) t).image (nodeWord (q+k-1)) ∪ (univ.image y).image (nodeWord (q+k))

theorem Split.make_eq (s : Split e t) (y) : make q y t=codes (words e y) := by
  rw [make,word_codes,s.cover]

theorem mono_eq {u v : Fin k → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (eq : univ.image u=univ.image v) : u=v := by
  have h : #(univ.image u)=k := by
    rw [card_image_of_injective _ hu.injective,card_univ,Fintype.card_fin]
  exact (orderEmbOfFin_unique h (fun i => mem_image_of_mem u (mem_univ i)) hu).trans
    (orderEmbOfFin_unique h (fun i => eq.symm ▸ mem_image_of_mem v (mem_univ i)) hv).symm

theorem recover_light (hy : Bounded (q+k+1) y) {z : ℕ} (hz : z ∈ Icc 1 (q+k)) :
    nodeWord (q+k-1) z ∈ make q y t ↔ z ∈ missing (q+k) t := by
  have p : 0<q+k := by have := mem_Icc.mp hz;omega
  have le : q+k=q+k-1+1 := by omega
  have ok : z ∈ Icc 1 (q+k-1+1) := by rwa [← le]
  refine ⟨fun h => ?_,fun h => mem_union_left _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨w,hw,eq⟩ := mem_image.mp h
    have b := (mem_sdiff.mp hw).1
    rwa [← Edge.read_inj (by rwa [← le]) ok eq]
  obtain ⟨w,hw,eq⟩ := mem_image.mp h
  have d := congrArg wt eq
  rw [Edge.weight (hy.sub hw),Edge.weight ok] at d
  omega

theorem recover_heavy (hy : Bounded (q+k+1) y) {z : ℕ} (hz : z ∈ Icc 1 (q+k+1)) :
    nodeWord (q+k) z ∈ make q y t ↔ z ∈ univ.image y := by
  refine ⟨fun h => ?_,fun h => mem_union_right _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨w,hw,eq⟩ := mem_image.mp h
    have b := mem_Icc.mp (mem_sdiff.mp hw).1
    have d := congrArg wt eq
    rw [Edge.weight (h:=q+k-1) (w:=w) (mem_Icc.mpr (by omega)),Edge.weight hz] at d
    omega
  obtain ⟨w,hw,eq⟩ := mem_image.mp h
  rwa [← Edge.read_inj (hy.sub hw) hz eq]

theorem recover_sets {z : Fin (k+1) → ℕ} {u : Fin k → ℕ}
    (hy : Bounded (q+k+1) y) (hz : Bounded (q+k+1) z)
    (ht : Bounded (q+k) t) (hu : Bounded (q+k) u)
    (eq : make q y t=make q z u) :
    univ.image y=univ.image z ∧ univ.image t=univ.image u := by
  constructor
  · ext x
    by_cases h : x ∈ Icc 1 (q+k+1)
    · rw [← recover_heavy (t:=t) hy h,← recover_heavy (t:=u) hz h,eq]
    exact iff_of_false (fun b => h (hy.sub b)) (fun b => h (hz.sub b))
  have em : missing (q+k) t=missing (q+k) u := by
    ext x
    by_cases h : x ∈ Icc 1 (q+k)
    · rw [← recover_light hy h,← recover_light hz h,eq]
    exact iff_of_false (fun b => h (mem_sdiff.mp b).1) (fun b => h (mem_sdiff.mp b).1)
  exact (Finset.sdiff_sdiff_eq_self ht.sub).symm.trans
    ((congrArg (fun s => Icc 1 (q+k) \ s) em).trans (Finset.sdiff_sdiff_eq_self hu.sub))

end WordBases.Pieces.WindowPoly.Path
