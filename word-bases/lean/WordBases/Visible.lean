module
public import WordBases.CutProduct
public import WordBases.Growth
public import WordBases.Sizes

/-! Count unordered word sets, including those with repeated weights.
For disjoint classes of sorted profiles there is no overlap of sets. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset Profiles
variable {m n L : ℕ} {a b : Fin m → ℕ} {c : Fin n → ℕ}
variable {S : Finset ℕ} {P Q : Set (Fin m → ℕ)}

theorem sorted_unique (ha : Monotone a) (hb : Monotone b)
    (sa : S ∈ fiber a) (sb : S ∈ fiber b) : a=b := by
  obtain ⟨X,_,x,rfl⟩ := sa
  obtain ⟨Y,v,y,eq⟩ := sb
  have inj : Function.Injective Y := by
    intro i j e
    by_contra ne
    have t : (blockMatrix Y).det = 0 := by
      apply Matrix.det_zero_of_row_eq ne
      funext k
      simp [blockMatrix,e]
    have q := ((unit_iff_blocks Y).mp v).2
    rw [t] at q
    norm_num at q
  have get (i : Fin m) : ∃ j, X j = Y i := by
    have mem : Y i ∈ codes X := by rw [eq];exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp mem
    exact ⟨j,hj⟩
  choose p hp using get
  have hp' : Function.Injective p := by
    intro i j h
    exact inj ((hp i).symm.trans ((congrArg X h).trans (hp j)))
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp')
  have same : a ∘ σ=b := by
    funext i
    change a (p i)=b i
    rw [← x, hp, y]
  have z : Monotone (a ∘ σ) := same.symm ▸ hb
  exact (Tuple.unique_monotone (σ:=Equiv.refl _) ha z).trans same

def collection (P : Set (Fin m → ℕ)) (L : ℕ) :=
  {S | ∃ a ∈ P, Short a ∧ S ∈ limited a L}

def visible (m L : ℕ) := collection (covered m) L

theorem collection_finite (P : Set (Fin m → ℕ)) (L : ℕ) :
    (collection P L).Finite := by
  apply (finite_toSet (range (2^L)).powerset).subset
  rintro S ⟨_,_,_,_,len⟩
  exact mem_powerset.mpr fun x h => mem_range.mpr (len x h)

theorem bounded_finite (m : ℕ) (c : Fin n → ℕ) (L : ℕ) :
    (bounded m c L).Finite := by
  apply (finite_toSet (range (2^L)).powerset).subset
  exact fun _ h => mem_powerset.mpr fun x hx => mem_range.mpr (h.2 x hx)

theorem separated (h : Disjoint P Q) (L : ℕ) :
    Disjoint (collection P L) (collection Q L) := by
  refine Set.disjoint_left.mpr ?_
  rintro S ⟨a,p,f,y⟩ ⟨b,q,g,z⟩
  have t := sorted_unique f.1.1 g.1.1 y.1 z.1
  exact Set.disjoint_left.mp h p (t.symm ▸ q)

theorem sum_union (h : Disjoint P Q) (L : ℕ) :
    (collection (P ∪ Q) L).ncard = (collection P L).ncard + (collection Q L).ncard := by
  have e : collection (P ∪ Q) L = collection P L ∪ collection Q L := by
    ext S
    constructor
    · rintro ⟨a,p|q,g,y⟩
      · exact .inl ⟨a,p,g,y⟩
      · exact .inr ⟨a,q,g,y⟩
    · rintro (⟨a,p,g,y⟩|⟨a,q,g,y⟩)
      · exact ⟨a,.inl p,g,y⟩
      · exact ⟨a,.inr q,g,y⟩
  rw [e,Set.ncard_union_eq (separated h L) (collection_finite P L) (collection_finite Q L)]

theorem visible_split (n L : ℕ) :
    (visible (n+5) L).ncard =
    (collection (one n) L).ncard + ((collection (two n) L).ncard +
    ((collection (equal n) L).ncard + (collection (mix n) L).ncard)) := by
  obtain ⟨d1,d2,d3⟩ := shape_disjoint n
  rw [visible,split_shapes,sum_union d1,sum_union d2,sum_union d3]

theorem visible_product (L : ℕ) (high : ∀ i, m ≤ c i) (stop : ∀ i, c i<m+n)
    (inClass : ∀ a : Fin m → ℕ, Short a → Short (Fin.append a c)) :
    (collection ((fun a => Fin.append a c) '' covered m) L).ncard =
      (visible m L).ncard * (bounded m c L).ncard := by
  have f {p : Finset ℕ × Finset ℕ} (h : p ∈ visible m L ×ˢ bounded m c L) :
      separate m (merge p) = p := by
    obtain ⟨b,_,_,y⟩ := h.1
    exact recover (b:=b) high ⟨y.1,h.2.1⟩
  have inj : Set.InjOn merge (visible m L ×ˢ bounded m c L) := by
    intro x hx y hy eq
    rw [← f hx,eq,f hy]
  have e : collection ((fun a => Fin.append a c) '' covered m) L =
      merge '' (visible m L ×ˢ bounded m c L) := by
    ext S
    constructor
    · rintro ⟨_,⟨a,h,rfl⟩,_,g⟩
      change S ∈ limited (Fin.append a c) L at g
      rw [cut_limited (fun i => (h.1.2 i).2) stop] at g
      obtain ⟨p,⟨x,y⟩,rfl⟩ := g
      exact ⟨p,⟨⟨a,h,h,x⟩,y⟩,rfl⟩
    · rintro ⟨p,⟨⟨a,h,g,x⟩,y⟩,rfl⟩
      refine ⟨Fin.append a c,⟨a,h,rfl⟩,inClass a g,?_⟩
      rw [cut_limited (fun i => (g.1.2 i).2) stop]
      exact ⟨p,⟨x,y⟩,rfl⟩
  rw [e,inj.ncard_image,Set.ncard_prod]

theorem visible_mono (m : ℕ) {L M : ℕ} (le : L≤M) :
    (visible m L).ncard ≤ (visible m M).ncard := by
  refine Set.ncard_le_ncard ?_ (collection_finite _ _)
  rintro S ⟨a,t,h,x,z⟩
  exact ⟨a,t,h,x,fun v hv => lt_of_lt_of_le (z v hv) (Nat.pow_le_pow_right (by decide) le)⟩

end WordBases.Pieces
