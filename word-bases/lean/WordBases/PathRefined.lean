module
public import WordBases.PathCorrespondence

/-! Fix the index before counting. Every positive number of right moves
has the same fiber size. Zero right moves has its own binomial coefficient. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

variable {a : ℕ}

def marked (M : ℕ) (r : Fin (k+1)) : Set (ChainData k) :=
  {z ∈ tagged M k | z.1=r}

def byMoves (M : ℕ) (r : Fin (k+1)) : Set ((Fin k → ℕ) × (Fin k → ℕ)) :=
  {z ∈ contractions M k | rightCount z.1 z.2=r.val}

def byGap (q a : ℕ) (r : Fin (k+1)) : Set (Finset ℕ) :=
  asSet q a '' marked (q+k+1-a) r

theorem right_image (M : ℕ) (r : Fin (k+1)) : asMap '' marked M r=byMoves M r := by
  ext z
  constructor
  · rintro ⟨⟨s,x,b⟩,⟨(h : Chain (floorAt s) M x b),eq⟩,rfl⟩
    refine ⟨h.distances.map s,?_⟩
    exact h.asMap_right.count.trans (congrArg Fin.val eq)
  rintro ⟨c,e⟩
  obtain ⟨⟨s,x,b⟩,(h : Chain (floorAt s) M x b),rfl⟩ := (map_bijection M k).surjOn c
  exact ⟨(s,x,b),⟨h,Fin.ext (h.asMap_right.count.symm.trans e)⟩,rfl⟩

theorem marked_count (M : ℕ) (r : Fin (k+1)) :
    (marked M r).ncard=(M+k-floorAt r).choose (2*k) := by
  let S := (range (M+k-floorAt r)).powersetCard (2*k)
  have c : (↑S : Set (Finset ℕ)).ncard=(M+k-floorAt r).choose (2*k) := by
    rw [Set.ncard_coe_finset,card_powersetCard,card_range]
  rw [← c]
  apply Set.ncard_congr (fun z _ => univ.image (joinPairs (floorAt r) z.2.1 z.2.2))
  · rintro ⟨s,x,b⟩ ⟨(h : Chain (floorAt s) M x b),eq⟩
    change s=r at eq
    subst s
    have a := h.join_sorted
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (a.bound j)
    rw [card_image_of_injective _ a.strict.injective,card_univ,Fintype.card_fin]
  · rintro ⟨s,x,b⟩ ⟨u,y,t⟩ ⟨(h : Chain (floorAt s) M x b),sr⟩
      ⟨(j : Chain (floorAt u) M y t),ur⟩ eq
    change s=r at sr
    change u=r at ur
    subst s u
    have e := mono_eq h.join_sorted.strict j.join_sorted.strict eq
    have w := h.join_back
    rw [e,j.join_back.1,j.join_back.2] at w
    rw [w.1,w.2]
  intro T ht
  obtain ⟨sub,sz⟩ : T ⊆ range (M+k-floorAt r) ∧ #T=2*k := mem_powersetCard.mp ht
  let v := T.orderEmbOfFin sz
  have h : Sorted (M+k-floorAt r) v :=
    ⟨v.strictMono,fun i => mem_range.mp (sub (orderEmbOfFin_mem _ sz i))⟩
  refine ⟨(r,firsts (floorAt r) v,lasts (floorAt r) v),⟨h.chain,rfl⟩,?_⟩
  exact (congrArg (fun f => univ.image f) (join_slots (floorAt r) v.strictMono)).trans
    (image_orderEmbOfFin_univ _ sz)

theorem count_moves (M : ℕ) (r : Fin (k+1)) :
    (byMoves M r).ncard=(M+k-floorAt r).choose (2*k) := by
  have u : marked M r ⊆ tagged M k := fun _ h => h.1
  rw [← right_image,← ((map_bijection M k).subset_left u).ncard_eq,marked_count]

theorem count_gap (q : ℕ) (r : Fin (k+1)) (pos : 0<a) (lim : a≤q+k+1) :
    (byGap q a r).ncard=(q+k+1-a+k-floorAt r).choose (2*k) := by
  have u : marked (q+k+1-a) r ⊆ tagged (q+k+1-a) k := fun _ h => h.1
  rw [byGap,← ((set_bijection q k pos lim).subset_left u).ncard_eq,marked_count]

theorem move_uniform (M : ℕ) (i j : Fin k) : (byMoves M i.succ).ncard=(byMoves M j.succ).ncard := by
  simp [count_moves,floorAt]

theorem byGap_iff (q : ℕ) (r : Fin (k+1)) (pos : 0<a) (lim : a≤q+k+1) (S : Finset ℕ) :
    S ∈ byGap q a r ↔ ∃ (y : Fin (k+1) → ℕ) (t : Fin k → ℕ),
      StrictMono y ∧ Bounded (q+k+1) y ∧ Bounded (q+k) t ∧
      Fits y t r ∧ lengthAt y r=a ∧ make q y t=S := by
  constructor
  · rintro ⟨⟨s,x,b⟩,⟨(h : Chain (floorAt s) (q+k+1-a) x b),eq⟩,rfl⟩
    change s=r at eq
    subst s
    exact ⟨ends r a b,cuts r a x,h.ends_strict r pos,h.ends_range r pos lim,h.cuts_range pos lim,
      h.fits r pos,ends_length _ _ _,rfl⟩
  rintro ⟨y,t,hy,hi,ht,f,l,rfl⟩
  obtain ⟨x,b,c,ey,et⟩ := contract (n:=q+k+1) hy hi ht pos f l
  exact ⟨(r,x,b),⟨c,rfl⟩,show make q (ends r a b) (cuts r a x)=_ by rw [ey,et]⟩

theorem preserves (q : ℕ) (r : Fin (k+1)) (pos : 0<a) (lim : a≤q+k+1)
    (S : ↥(level q k a)) :
    S.val ∈ byGap q a r ↔
      (correspondence q k pos lim S).val ∈ byMoves (q+k+1-a) r := by
  let f := (set_bijection q k pos lim).equiv _
  obtain ⟨z,rfl⟩ := f.surjective S
  have t : (correspondence q k pos lim (f z)).val=asMap z.val := by
    change (((map_bijection (q+k+1-a) k).equiv _) (f.symm (f z))).val=_
    rw [Equiv.symm_apply_apply]
    rfl
  rw [t,← right_image]
  change asSet q a z.val ∈ asSet q a '' marked (q+k+1-a) r ↔ _
  constructor
  · rintro ⟨w,hw,e⟩
    have u := (set_bijection q k pos lim).injOn hw.1 z.property e
    exact ⟨w,hw,congrArg asMap u⟩
  rintro ⟨w,hw,e⟩
  have u := (map_bijection (q+k+1-a) k).injOn hw.1 z.property e
  exact ⟨w,hw,congrArg (asSet q a) u⟩

theorem contraction_count (M k : ℕ) : (contractions M k).ncard=total M k := by
  by_cases h : k≤M
  · have e := level_contraction (M-k) k (show 0<1 by decide) (by omega)
    rw [level_one,initial,show M-k+k+1-1=M by omega,show M-k+2*k=M+k by omega] at e
    exact e.symm
  have empty : contractions M k=∅ := by
    ext z
    apply iff_of_false _ (Set.notMem_empty _)
    rintro (c : Contraction M z.1 z.2)
    have e := Finset.card_le_card c.dom.sub
    rw [card_image_of_injective _ c.domain.injective,card_univ,Fintype.card_fin,Nat.card_Icc] at e
    omega
  rw [empty,Set.ncard_empty,total,Nat.choose_eq_zero_of_lt (show M+k<2*k by omega),
    Nat.choose_eq_zero_of_lt (show M+k-1<2*k by omega),mul_zero,add_zero]

end WordBases.Pieces.WindowPoly.Path
