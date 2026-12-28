module
public import WordBases.PathInterleave

/-! The finite set is a disjoint union over the position of the skipped gap.
There are k identical summands beyond the distinguished first gap. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

def subsets (M k : ℕ) : Finset ((_ : Fin (k+1)) × Finset ℕ) :=
  univ.sigma fun r => (range (M+k-floorAt r)).powersetCard (2*k)

def total (M k : ℕ) := (M+k).choose (2*k)+k*(M+k-1).choose (2*k)

theorem subsets_card (M k : ℕ) : #(subsets M k)=total M k := by
  simp [subsets,card_sigma,card_powersetCard,Fin.sum_univ_succ,floorAt,total]

def tuples (M k : ℕ) : Set (Fin (k+1) × (Fin (2*k) → ℕ)) :=
  {z | Sorted (M+k-floorAt z.1) z.2}

theorem tuple_count (M k : ℕ) : (tuples M k).ncard=total M k := by
  rw [← subsets_card,← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun z _ => (⟨z.1,univ.image z.2⟩ : (_ : Fin (k+1)) × Finset ℕ))
  · rintro ⟨r,f⟩ (h : Sorted (M+k-floorAt r) f)
    apply mem_sigma.mpr
    refine ⟨mem_univ _,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (h.bound j)
    exact (card_image_of_injective _ h.strict.injective).trans
      ((card_univ).trans (Fintype.card_fin _))
  · rintro ⟨r,f⟩ ⟨s,g⟩ (h : Sorted (M+k-floorAt r) f) (j : Sorted (M+k-floorAt s) g) e
    have fst : r=s := congrArg Sigma.fst e
    have snd : univ.image f=univ.image g :=
      congrArg (fun z : (_ : Fin (k+1)) × Finset ℕ => z.2) e
    exact Prod.ext fst (mono_eq h.strict j.strict snd)
  rintro ⟨r,S⟩ h
  obtain ⟨b,d⟩ : S ⊆ range (M+k-floorAt r) ∧ #S=2*k :=
    mem_powersetCard.mp (mem_sigma.mp h).2
  refine ⟨(r,S.orderEmbOfFin d),⟨(S.orderEmbOfFin d).strictMono,
    fun i => mem_range.mp (b (orderEmbOfFin_mem _ d i))⟩,?_⟩
  exact congrArg (Sigma.mk r) (image_orderEmbOfFin_univ S d)

def insertGap (a : ℕ) (r : Fin (k+1)) (f : Fin (2*k) → ℕ) :=
  (ends r a (lasts (floorAt r) f),cuts r a (firsts (floorAt r) f))

theorem pattern_count (q k : ℕ) (p : 0<a) (lim : a≤q+k+1) :
    (patterns q k a).ncard=total (q+k+1-a) k := by
  rw [← tuple_count]
  symm
  apply Set.ncard_congr (fun z _ => insertGap a z.1 z.2)
  · rintro ⟨r,f⟩ (h : Sorted (q+k+1-a+k-floorAt r) f)
    exact h.chain.expand p lim
  · rintro ⟨r,f⟩ ⟨s,g⟩ (h : Sorted (q+k+1-a+k-floorAt r) f)
      (j : Sorted (q+k+1-a+k-floorAt s) g) e
    obtain ⟨rs,hx,hb⟩ := expand_inj (r:=r) (s:=s) h.chain j.chain p e
    subst s
    refine Prod.ext rfl ?_
    show f=g
    rw [← join_slots (floorAt r) h.strict,hx,hb,join_slots _ j.strict]
  rintro ⟨y,t⟩ ⟨hy,hi,ht,r,f,l⟩
  obtain ⟨x,b,c,ey,et⟩ := contract (n:=q+k+1) hy hi ht p f l
  refine ⟨(r,joinPairs (floorAt r) x b),c.join_sorted,?_⟩
  change insertGap a r (joinPairs (floorAt r) x b)=(y,t)
  rw [insertGap,c.join_back.1,c.join_back.2,ey,et]

end WordBases.Pieces.WindowPoly.Path
