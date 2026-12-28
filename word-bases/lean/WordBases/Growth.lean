module
public import WordBases.Six

/-! Finite length counts. All counts are for sets with no ordering of the rows. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows Finset

/-- Prefixes of at most L bits and at most k ones. -/
def prefixes (L k : ℕ) := (range (2^L)).filter fun q => wt q ≤ k

theorem mem_prefixes {L k q : ℕ} : q ∈ prefixes L k ↔ q < 2^L ∧ wt q ≤ k := by
  simp [prefixes]

private theorem zero_weight {q : ℕ} (h : wt q ≤ 0) : q = 0 := by
  induction q using Nat.binaryRec with
  | zero => rfl
  | bit b q ih =>
    cases b with
    | false => rw [Nat.bit_false,wt_even] at h; simp [ih h]
    | true => rw [Nat.bit_true,wt_odd] at h; omega

private theorem count_zero (L : ℕ) : #(prefixes L 0) = 1 := by
  have e : prefixes L 0 = {0} := by
    ext q
    rw [mem_prefixes,mem_singleton]
    exact ⟨fun h => zero_weight h.2, by rintro rfl; simp⟩
  rw [e,card_singleton]

private theorem count_step (L k : ℕ) :
    #(prefixes (L+1) (k+1)) = #(prefixes L (k+1)) + #(prefixes L k) := by
  let A := (prefixes L (k+1)).image (fun q => 2*q)
  let B := (prefixes L k).image (fun q => 2*q+1)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,eq⟩ := mem_image.mp hy
    omega
  have e : prefixes (L+1) (k+1) = A ∪ B := by
    ext q
    rw [mem_prefixes,pow_succ,mem_union]
    constructor
    · rintro ⟨b,h⟩
      rcases Nat.mod_two_eq_zero_or_one q with t|t
      · have z : q = 2*(q/2) := by omega
        rw [z,wt_even] at h
        exact Or.inl (mem_image.mpr ⟨q/2,mem_prefixes.mpr ⟨by omega,h⟩,z.symm⟩)
      · have z : q = 2*(q/2)+1 := by omega
        rw [z,wt_odd] at h
        exact Or.inr (mem_image.mpr ⟨q/2,mem_prefixes.mpr ⟨by omega,by omega⟩,z.symm⟩)
    · rintro (h|h) <;> obtain ⟨q,hq,rfl⟩ := mem_image.mp h <;>
        obtain ⟨a,b⟩ := mem_prefixes.mp hq
      · rw [wt_even]; exact ⟨by omega,b⟩
      · rw [wt_odd]; exact ⟨by omega,by omega⟩
  rw [e,card_union_of_disjoint dis]
  unfold A B
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega),
      card_image_of_injective _ (by intro a b h; dsimp at h; omega)]

private theorem initial (k : ℕ) : #(prefixes 0 k) = 1 := by
  have e : prefixes 0 k = {0} := by
    ext q
    rw [mem_prefixes,mem_singleton,pow_zero]
    exact ⟨fun h => by omega,by rintro rfl; simp⟩
  rw [e,card_singleton]

private theorem count_one (L : ℕ) : #(prefixes L 1) = 1+L := by
  induction L with
  | zero => exact initial 1
  | succ n ih => rw [count_step n 0,count_zero,ih]; omega

theorem count_two (L : ℕ) : #(prefixes L 2) = 1+L+L.choose 2 := by
  induction L with
  | zero => decide +kernel
  | succ n ih =>
    have e : (n+1).choose 2 = n+n.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1
    rw [count_step n 1,count_one,ih,e]; omega

theorem six_count (L : ℕ) :
    #((prefixes L 2).image (fun q => codes (six q))) = 1+L+L.choose 2 := by
  rw [card_image_of_injective _ six_injective, count_two]

/-- All unordered bases at arity m with each word of length at most L. -/
noncomputable def bounded (m L : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range (2^L)).powerset.filter (fun S => S ∈ bases m)

theorem mem_bounded {m L : ℕ} {S : Finset ℕ} :
    S ∈ bounded m L ↔ S ∈ bases m ∧ ∀ x ∈ S, x < 2^L := by
  classical
  rw [bounded,mem_filter,mem_powerset,and_comm]
  exact and_congr_right fun _ => ⟨fun h x hx => mem_range.mp (h hx),fun h x hx => mem_range.mpr (h x hx)⟩

private theorem in_bound {m L : ℕ} {W : Fin m → ℕ} (h : Sharp.IsUnitFamily W)
    (hw : ∀ i, W i < 2^L) : codes W ∈ bounded m L := by
  apply mem_bounded.mpr
  refine ⟨⟨W,h,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact hw i

theorem lower_six (L : ℕ) :
    1+(L+3)+(L+3).choose 2 ≤ #(bounded 6 (6+L)) := by
  rw [← six_count (L+3)]
  apply card_le_card
  intro S h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_prefixes.mp hq
  apply in_bound ((six_iff q).mpr b)
  intro i
  cases i using Fin.cases with
  | zero =>
    change 8*q+7 < _
    rw [show 6+L = 3+(L+3) by omega,pow_add]
    omega
  | succ i =>
    have b : anchors6 i < 2^6 := by revert i; decide
    exact lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))

theorem lower_five (L : ℕ) : L+3 ≤ #(bounded 5 (5+L)) := by
  have one : 1 ≤ 2^L := Nat.two_pow_pos L
  rw [← card_range (L+3)]
  apply card_le_card_of_injOn (fun t => codes (five t))
  · intro t ht
    apply in_bound (five_unit _)
    intro i
    have bound := Nat.pow_le_pow_right (n:=2) (by decide)
      (show t ≤ 2+L by have h := mem_range.mp ht; omega)
    rw [pow_add] at bound
    rw [pow_add]
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [five,moving] <;> omega
  · intro s _ t _ h
    apply (five_mark s t).mp
    change codes (five s) = codes (five t) at h
    rw [← h]
    exact (five_mark s s).mpr rfl

theorem bounded_pos (m L : ℕ) : 1 ≤ #(bounded m (m+L)) := by
  apply card_pos.mpr
  refine ⟨codes (Sharp.ones m),in_bound ?_ ?_⟩
  · refine ⟨fun i => ?_,by rw [Sharp.ones_det,one_pow]⟩
    rw [Sharp.ones,wt_mersenne]
    exact i.isLt
  · intro i
    rw [Sharp.ones]
    have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show i.val ≤ m+L by omega)
    have := Nat.two_pow_pos i.val
    omega

private theorem unpack_bound {m L : ℕ} (S : ↥(bounded m L)) :
    ∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧ S.val = codes W ∧ ∀ i, W i < 2^L := by
  obtain ⟨⟨W,h,e⟩,b⟩ := mem_bounded.mp S.property
  exact ⟨W,h,e,fun i => b _ (by rw [e]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩

/-- Product law for length-restricted counts, with the full length budget
available to the first block. -/
theorem bounded_product (m n L : ℕ) :
    #(bounded m (m+L)) * #(bounded n L) ≤ #(bounded (m+n) (m+L)) := by
  classical
  let A := bounded m (m+L)
  let D := bounded n L
  let E := bounded (m+n) (m+L)
  let X (a : ↥A) := Classical.choose (unpack_bound a)
  let Y (b : ↥D) := Classical.choose (unpack_bound b)
  have hx (a : ↥A) := Classical.choose_spec (unpack_bound a)
  have hy (b : ↥D) := Classical.choose_spec (unpack_bound b)
  have good (a : ↥A) (b : ↥D) : codes (join (X a) (Y b)) ∈ E := by
    apply in_bound (join_unit (hx a).1 (hy b).1)
    intro i
    cases i using Fin.addCases with
    | left j => rw [join_left]; exact (hx a).2.2 j
    | right j =>
      rw [join_right,appendOnes,pow_add]
      have up : Y b j + 1 ≤ 2^L := (hy b).2.2 j
      change 2^m*(Y b j+1)-1 < 2^m*2^L
      have := Nat.mul_le_mul_left (2^m) up
      have pos : 0 < 2^m * 2^L := by positivity
      omega
  let f (p : ↥A × ↥D) : ↥E := ⟨_,good p.1 p.2⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have eq : codes (join (X a) (Y b)) = codes (join (X c) (Y d)) := congrArg Subtype.val e
    obtain ⟨l,r⟩ := join_injective (hx a).1 (hx c).1 eq
    exact Prod.ext (Subtype.ext ((hx a).2.1.trans (l.trans (hx c).2.1.symm)))
      (Subtype.ext ((hy b).2.1.trans (r.trans (hy d).2.1.symm)))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

private theorem product_common (m n L : ℕ) :
    #(bounded m (m+L)) * #(bounded n (n+L)) ≤ #(bounded (m+n) (m+n+L)) := by
  have d : bounded m (m+L) ⊆ bounded m (m+(n+L)) := by
    intro S h
    obtain ⟨u,v⟩ := mem_bounded.mp h
    exact mem_bounded.mpr ⟨u,fun x hx => lt_of_lt_of_le (v x hx)
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [add_assoc m n L]
  exact (Nat.mul_le_mul_right _ (card_le_card d)).trans (bounded_product _ _ _)

private theorem repeat_five (r h L : ℕ) :
    (L+3)^h ≤ #(bounded (r+5*h) (r+5*h+L)) := by
  induction h with
  | zero => simpa using bounded_pos r L
  | succ h ih =>
    rw [pow_succ,Nat.mul_succ 5 h,← add_assoc]
    exact (Nat.mul_le_mul ih (lower_five L)).trans (product_common _ _ _)

/-- A quantitative lower bound in any arity r+5h+6k with a surplus of L bits. -/
theorem growth (r h k L : ℕ) :
    (L+3)^h * (1+(L+3)+(L+3).choose 2)^k ≤
      #(bounded (r+5*h+6*k) (r+5*h+6*k+L)) := by
  induction k with
  | zero => simpa using repeat_five r h L
  | succ k ih =>
    rw [pow_succ,← mul_assoc,Nat.mul_succ 6 k,← add_assoc (r+5*h)]
    exact (Nat.mul_le_mul ih (lower_six L)).trans (product_common _ _ _)

end WordBases
