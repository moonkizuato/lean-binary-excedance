module
public import WordBases.Multiplicity

/-! Appending a singleton or pair preserves the entire multiplicity, including
infinite multiplicity, and preserves the best known witness budgets. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open SequenceProofs RisingRows Finset Tiles Tail
open scoped ENat
variable {m n k : ℕ} {b : Fin m → ℕ}

/-- Extend the weight list by n copies of the new maximum. -/
def extend (b : Fin m → ℕ) (n : ℕ) : Fin (m+n) → ℕ :=
  Fin.append b (fun _ => m+n-1)

private def fixed (m : ℕ) (Y : Fin n → ℕ) : Prop :=
  (∀ j, wt (Y j) = m+n-1 ∧ Y j < 2^(m+n)) ∧
  ∀ X : Fin m → ℕ, (∀ i, wt (X i)<m) →
    (Sharp.IsUnitFamily X → Sharp.IsUnitFamily (Fin.append X Y)) ∧
    ∀ Z : Fin n → ℕ, (∀ j, wt (Z j)=m+n-1) → Sharp.IsUnitFamily (Fin.append X Z) →
      Sharp.IsUnitFamily X ∧ codes Z=codes Y

private theorem forced (m : ℕ) (hn : n=1 ∨ n=2) : ∃ Y : Fin n → ℕ, fixed m Y := by
  rcases hn with rfl|rfl
  · refine ⟨![2^m-1],?_,?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      change wt (2^m-1)=m+1-1 ∧ 2^m-1 < 2^(m+1)
      rw [wt_mersenne,pow_succ]
      have := Nat.two_pow_pos m
      omega
    intro X hx
    refine ⟨fun u => (Tiles.one_iff X hx (wt_mersenne _)).mpr ⟨u,rfl⟩,?_⟩
    intro Z w v
    have z : Z = ![Z 0] := by funext j; rw [Subsingleton.elim j 0]; rfl
    have a : wt (Z 0) = m := w 0
    rw [z] at v
    obtain ⟨u,p⟩ := (Tiles.one_iff X hx a).mp v
    exact ⟨u,by rw [z,p]⟩
  · refine ⟨![2^(m+1)-1,bent m],?_,?_⟩
    · intro i
      have p := Nat.two_pow_pos m
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · change wt (2^(m+1)-1)=m+1 ∧ 2^(m+1)-1 < 2^(m+2)
        rw [wt_mersenne,pow_succ _ (m+1),pow_succ]
        omega
      · change wt (bent m)=m+1 ∧ bent m < 2^(m+2)
        rw [(bent_spec _).1,bent,pow_add]
        omega
    intro X hx
    refine ⟨fun u => (Tiles.two_iff X hx (wt_mersenne _) (bent_spec m).1).mpr
      ⟨u,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro Z w v
    have z : Z = ![Z 0,Z 1] := by
      funext i
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
    have a : wt (Z 0)=m+1 := w 0
    have d : wt (Z 1)=m+1 := w 1
    rw [z] at v
    obtain ⟨u,p⟩ := (Tiles.two_iff X hx a d).mp v
    refine ⟨u,?_⟩
    rcases p with ⟨e,f⟩|⟨f,e⟩
    · rw [z,e,f]
    · rw [z,e,f]
      ext a
      simp [codes,Fin.exists_fin_succ,or_comm]

theorem append_codes (X : Fin m → ℕ) (Y : Fin n → ℕ) :
    codes (Fin.append X Y) = codes X ∪ codes Y := by
  ext x
  simp only [codes,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left j => exact Or.inl ⟨j,(Fin.append_left _ _ _).symm⟩
    | right j => exact Or.inr ⟨j,(Fin.append_right _ _ _).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ i⟩
    · exact ⟨_,Fin.append_right _ _ i⟩

private theorem away {Y : Fin n → ℕ} (hn : n=1 ∨ n=2) (hy : fixed m Y)
    {S : Finset ℕ} (hs : S ∈ fiber b) :
    (S ∪ codes Y).filter (fun x => wt x<m) = S := by
  obtain ⟨X,u,_,rfl⟩ := hs
  ext x
  rw [mem_filter,mem_union]
  constructor
  · rintro ⟨a|a,l⟩
    · exact a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    rw [(hy.1 j).1] at l
    omega
  · intro a
    refine ⟨Or.inl a,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact u.1 i

private theorem match_weights {X : Fin m → ℕ} {Y : Fin n → ℕ}
    (hy : fixed m Y) (w : ∀ i, wt (X i) = b i) :
    ∀ i, wt (Fin.append X Y i) = extend b n i := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left,extend,Fin.append_left,w]
  | right j => rw [Fin.append_right,extend,Fin.append_right]; exact (hy.1 j).1

theorem extend_count (ok : b ∈ Profiles.allowed m) (hn : n=1 ∨ n=2) :
    (fiber (extend b n)).encard = (fiber b).encard := by
  obtain ⟨Y,hy⟩ := forced m hn
  let f (S : Finset ℕ) := S ∪ codes Y
  have fw : Set.MapsTo f (fiber b) (fiber (extend b n)) := by
    rintro S ⟨X,u,w,rfl⟩
    exact ⟨_,(hy.2 X u.1).1 u,match_weights hy w,(append_codes X Y).symm⟩
  have bw : fiber (extend b n) ⊆ f '' fiber b := by
    rintro S ⟨W,u,w,rfl⟩
    let X (i : Fin m) := W (Fin.castAdd n i)
    let Z (j : Fin n) := W (Fin.natAdd m j)
    have e : Fin.append X Z = W := Fin.append_castAdd_natAdd
    have wx (i : Fin m) : wt (X i)=b i := by unfold X; rw [w,extend,Fin.append_left]
    have wz (j : Fin n) : wt (Z j)=m+n-1 := by unfold Z; rw [w,extend,Fin.append_right]
    have hx (i : Fin m) : wt (X i) < m := by rw [wx]; exact (ok.2 i).2
    obtain ⟨hx',ey⟩ := (hy.2 X hx).2 Z wz (e.symm ▸ u)
    refine ⟨codes X,⟨_,hx',wx,rfl⟩,?_⟩
    rw [← e,append_codes,ey]
  refine le_antisymm ((Set.encard_le_encard bw).trans (Set.encard_image_le _ _))
    (Set.encard_le_encard_of_injOn fw ?_)
  intro S a T d e
  change S ∪ codes Y = T ∪ codes Y at e
  rw [← away hn hy a,e,away hn hy d]

theorem many.extend_tail (h : many b k) (hn : n=1 ∨ n=2) :
    many (extend b n) k := by
  obtain ⟨W,inj,hw⟩ := h
  obtain ⟨Y,hy⟩ := forced m hn
  refine ⟨fun i => Fin.append (W i) Y,?_,?_⟩
  · intro i j e
    have mem (a : Fin k) : codes (W a) ∈ fiber b := ⟨_,(hw a).1,(hw a).2.1,rfl⟩
    apply inj
    change codes (Fin.append (W i) Y) = codes (Fin.append (W j) Y) at e
    rw [append_codes,append_codes] at e
    rw [← away hn hy (mem i),e,away hn hy (mem j)]
  · intro i
    obtain ⟨u,w,l⟩ := hw i
    refine ⟨(hy.2 _ u.1).1 u,match_weights hy w,?_⟩
    intro j
    change Fin.append (W i) Y j < _
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact lt_of_lt_of_le (l j) (Nat.pow_le_pow_right (by decide) (by omega))
    | right j =>
      rw [Fin.append_right]
      exact lt_of_lt_of_le (hy.1 j).2 (Nat.pow_le_pow_right (by decide) (by omega))

end Multiplicity
end WordBases
