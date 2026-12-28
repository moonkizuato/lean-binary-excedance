module
public import WordBases.Spectrum

/-! Small multiplicities of a prescribed weight profile. The counts are of
unordered sets. Extended natural cardinalities also cover infinite fibers. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open SequenceProofs RisingRows Finset Profiles Tiles
open scoped ENat
variable {m n k : ℕ} {b : Fin m → ℕ}

/-- All unordered bases with the given weights, in the displayed order. -/
def fiber (b : Fin m → ℕ) : Set (Finset ℕ) :=
  {S | ∃ X : Fin m → ℕ, Sharp.IsUnitFamily X ∧ (∀ i, wt (X i) = b i) ∧ S = codes X}

/-- The subcollection with at most L bits in every word. -/
def limited (b : Fin m → ℕ) (L : ℕ) : Set (Finset ℕ) :=
  {S | S ∈ fiber b ∧ ∀ x ∈ S, x < 2^L}

/-- Extra bits for witnesses numbered 0 through 6. -/
def extra (i : ℕ) : ℕ :=
  if i=0 then 0 else if i<4 then 1 else if i=4 then 2 else if i=5 then 3 else 5

theorem extra_mono : Monotone extra := by
  intro i j le
  unfold extra
  split_ifs <;> omega

/-- One indexed collection, with a separate length bound for each witness. -/
def many (b : Fin m → ℕ) (k : ℕ) : Prop :=
  ∃ W : Fin k → Fin m → ℕ,
    (∀ i j, codes (W i) = codes (W j) → i=j) ∧
    ∀ i, Sharp.IsUnitFamily (W i) ∧ (∀ j, wt (W i j)=b j) ∧
      ∀ j, W i j < 2^(m+extra i.val)

theorem many.lower {r : ℕ} (h : many b k) (hr : r ≤ k) :
    (r : ℕ∞) ≤ (limited b (m+extra (r-1))).encard := by
  obtain ⟨W,inj,hw⟩ := h
  let f (i : Fin r) := codes (W (Fin.castLE hr i))
  have a : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val k) (inj _ _ e))
  have sub : (↑(univ.image f) : Set (Finset ℕ)) ⊆ limited b (m+extra (r-1)) := by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨u,w,l⟩ := hw (Fin.castLE hr i)
    refine ⟨⟨_,u,w,rfl⟩,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have e : (Fin.castLE hr i).val ≤ r-1 := by change i.val ≤ r-1; omega
    exact lt_of_lt_of_le (l j) (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (extra_mono e) m))
  have t := Set.encard_le_encard sub
  rwa [Set.encard_coe_eq_coe_finsetCard,card_image_of_injective _ a,card_fin] at t

theorem many.total (h : many b k) : (k : ℕ∞) ≤ (fiber b).encard :=
  (h.lower le_rfl).trans (Set.encard_le_encard fun _ hs => hs.1)

theorem singleton_iff (h : b ∈ actual m) : (fiber b).encard = 1 ↔ rigid b := by
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨S,e⟩ X Y u v w z
    have a : codes X ∈ fiber b := ⟨_,u,w,rfl⟩
    have c : codes Y ∈ fiber b := ⟨_,v,z,rfl⟩
    rw [e,Set.mem_singleton_iff] at a c
    exact a.trans c.symm
  · intro r
    obtain ⟨X,u,w⟩ := h.2
    refine ⟨codes X,Set.ext fun S => ?_⟩
    constructor
    · rintro ⟨Y,v,z,rfl⟩
      exact Set.mem_singleton_iff.mpr (r Y X v u z w)
    · rintro (rfl : S=codes X)
      exact ⟨_,u,w,rfl⟩

theorem first (h : b ∈ actual m) : many b 1 := by
  have ok : b ∈ Profiles.allowed m := actual_eq m ▸ h
  obtain ⟨X,⟨u,t,w⟩,_⟩ := Runs.profile_unique b ok.2
  obtain ⟨a,rfl⟩ := Runs.normal_form u t
  refine ⟨fun _ => Runs.realize a,fun i j _ => Subsingleton.elim i j,fun i => ⟨u,w,?_⟩⟩
  intro j
  exact lt_of_lt_of_le (realize_length a j) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem odd_part (p a : ℕ) (X : Fin m → ℕ) :
    2*a+1 ∈ codes (prependEven p X) ↔ a ∈ codes X := by
  simp only [codes,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => rw [prepend_zero] at h; omega
    | succ j => rw [prepend_succ] at h; exact ⟨j,by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,prepend_succ p X i⟩

/-- Prepend any admissible first weight. The unique even word records it. -/
theorem pad {c : Fin (m+1) → ℕ} (ok : c ∈ Profiles.allowed (m+1))
    (h : many (fun i : Fin m => c i.succ-1) k) : many c k := by
  obtain ⟨W,inj,hw⟩ := h
  let p := 2^(c 0)-1
  have a : wt p = c 0 := wt_mersenne _
  have small : c 0 ≤ m := Nat.le_of_lt_succ (ok.2 0).2
  refine ⟨fun i => prependEven p (W i),?_,?_⟩
  · intro i j e
    apply inj
    ext x
    rw [← odd_part p x,← odd_part p x (W j),e]
  intro i
  obtain ⟨u,w,l⟩ := hw i
  have e (j : Fin (m+1)) : wt (prependEven p (W i) j) = c j := by
    cases j using Fin.cases with
    | zero => rw [prepend_zero,wt_even,a]
    | succ j =>
      rw [prepend_succ,wt_odd,w]
      have f := (ok.2 j.succ).1
      rw [Fin.val_succ] at f
      exact Nat.sub_add_cancel (by omega)
  refine ⟨⟨fun j => by rw [e]; exact (ok.2 j).2,?_⟩,e,?_⟩
  · rw [prepend_det _ _ (a.le.trans small) u.1,first_ones,Nat.cast_one,one_mul,u.2]
  · intro j
    change prependEven p (W i) j < _
    rw [show m+1+extra i.val=m+extra i.val+1 by omega,pow_succ]
    cases j using Fin.cases with
    | zero =>
      rw [prepend_zero]
      have : 2^(c 0) ≤ 2^(m+extra i.val) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos (c 0)
      unfold p
      omega
    | succ j => rw [prepend_succ]; have := l j; omega

end Multiplicity
end WordBases
