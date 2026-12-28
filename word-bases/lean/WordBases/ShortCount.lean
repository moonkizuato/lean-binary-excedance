module
public import WordBases.ShortPieces

/-! Counting the profiles that satisfy the short-piece criterion.
This section counts weight lists, independently of their fibers. -/
@[expose] public section
namespace WordBases.Pieces
open Profiles Multiplicity

def covered (n : ℕ) := {b : Fin n → ℕ | Short b}

theorem realized {n : ℕ} : covered n ⊆ actual n := by
  rw [actual_eq]
  exact fun _ h => h.1

theorem finite (n : ℕ) : (covered n).Finite := by
  have h : (allowed n).Finite := by
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective
      (fun b : Profile n => fun i : Fin n => (⟨b.val i,(b.property.2 i).2⟩:Fin n))
      (fun _ _ eq => Subtype.ext (funext fun i => congrArg (@Fin.val n) (congrFun eq i)))
  exact h.subset (fun _ t => t.1)

theorem small_count {n : ℕ} (h : n≤4) : (covered n).ncard = catalan n := by
  have e : covered n = actual n := by
    rw [actual_eq]
    exact Set.Subset.antisymm (fun _ s => s.1) (fun _ a => Short.base h a)
  rw [e,count]

def one (n : ℕ) := (fun a => extend a 1) '' covered (n+4)
def two (n : ℕ) := (fun a => extend a 2) '' covered (n+3)
def equal (n : ℕ) := (fun a => extend a 3) '' covered (n+2)
def mix (n : ℕ) := mixed '' covered (n+2)

theorem split_shapes (n : ℕ) :
    covered (n+5) = one n ∪ (two n ∪ (equal n ∪ mix n)) := by
  ext w
  constructor
  · intro p
    exact Short.cases_last p
  · rintro (⟨a,h,rfl⟩|⟨a,h,rfl⟩|⟨a,h,rfl⟩|⟨a,h,rfl⟩)
    · exact Short.eqTail h (by omega) (by omega) (by omega)
    · exact Short.eqTail h (by omega) (by omega) (by omega)
    · exact Short.eqTail h (by omega) (by omega) (by omega)
    · exact Short.mixTail h (by omega)

private theorem append_injective (m k : ℕ) :
    Function.Injective (fun a : Fin m → ℕ => extend a k) := by
  intro a b eq
  funext i
  have h := congrFun eq (i.castAdd k)
  simp only [extend,Fin.append_left] at h
  exact h

private theorem mix_injective (m : ℕ) :
    Function.Injective (fun a : Fin m → ℕ => mixed a) := by
  intro a b eq
  funext i
  have h := congrFun eq (i.castAdd 3)
  simp only [mixed,Fin.append_left] at h
  exact h

private def tag (n : ℕ) (w : Fin (n+5) → ℕ) : ℕ :=
  if w ⟨n+3,by omega⟩ < n+4 then 0
  else if w ⟨n+2,by omega⟩ < n+3 then 1
  else if w ⟨n+2,by omega⟩ = n+4 then 2 else 3

variable {n : ℕ} {w : Fin (n+5) → ℕ}
private theorem tag_one (h : w ∈ one n) : tag n w = 0 := by
  obtain ⟨a,p,rfl⟩ := h
  have t : extend a 1 ((Fin.last (n+3)).castAdd 1) < n+4 := by
    rw [extend,Fin.append_left]
    exact (p.1.2 _).2
  exact ite_eq_left t

private theorem tag_two (h : w ∈ two n) : tag n w = 1 := by
  obtain ⟨a,p,rfl⟩ := h
  have t : extend a 2 ((Fin.last (n+2)).castAdd 2) < n+3 := by
    rw [extend,Fin.append_left]
    exact (p.1.2 _).2
  have hi : extend a 2 ⟨n+3,by omega⟩ = n+4 := by
    change extend a 2 (Fin.natAdd (n+3) (0:Fin 2)) = n+4
    rw [extend,Fin.append_right]; omega
  unfold tag
  change extend a 2 ⟨n+2,by omega⟩ < n+3 at t
  dsimp only
  split <;> omega

private theorem tag_equal (h : w ∈ equal n) : tag n w = 2 := by
  obtain ⟨a,_,rfl⟩ := h
  have hi : extend a 3 ⟨n+3,by omega⟩ = n+4 := by
    change extend a 3 (Fin.natAdd (n+2) (1:Fin 3)) = n+4
    rw [extend,Fin.append_right]; omega
  have lo : extend a 3 ⟨n+2,by omega⟩ = n+4 := by
    change extend a 3 (Fin.natAdd (n+2) (0:Fin 3)) = n+4
    rw [extend,Fin.append_right]; omega
  unfold tag
  dsimp only
  split <;> [omega; split <;> omega]

private theorem tag_mix (h : w ∈ mix n) : tag n w = 3 := by
  obtain ⟨a,_,rfl⟩ := h
  have hi : mixed a ⟨n+3,by omega⟩ = n+4 := by
    change mixed a (Fin.natAdd (n+2) (1:Fin 3)) = n+4
    rw [mixed,Fin.append_right]; rfl
  have lo : mixed a ⟨n+2,by omega⟩ = n+3 := by
    change mixed a (Fin.natAdd (n+2) (0:Fin 3)) = n+3
    rw [mixed,Fin.append_right]; rfl
  unfold tag
  rw [hi,lo,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem shape_disjoint (n : ℕ) :
    Disjoint (one n) (two n ∪ (equal n ∪ mix n)) ∧
    Disjoint (two n) (equal n ∪ mix n) ∧ Disjoint (equal n) (mix n) := by
  have d1 : Disjoint (one n) (two n ∪ (equal n ∪ mix n)) := by
    refine Set.disjoint_left.mpr ?_
    intro w h t
    have := tag_one h
    rcases t with t|t|t
    · have := tag_two t; omega
    · have := tag_equal t; omega
    · have := tag_mix t; omega
  have d2 : Disjoint (two n) (equal n ∪ mix n) := by
    refine Set.disjoint_left.mpr ?_
    intro w h t
    have := tag_two h
    rcases t with t|t
    · have := tag_equal t; omega
    · have := tag_mix t; omega
  have d3 : Disjoint (equal n) (mix n) := by
    refine Set.disjoint_left.mpr ?_
    intro w h t
    have := tag_equal h
    have := tag_mix t
    omega
  exact ⟨d1,d2,d3⟩

theorem recurrence (n : ℕ) :
    (covered (n+5)).ncard = (covered (n+4)).ncard +
      (covered (n+3)).ncard + 2*(covered (n+2)).ncard := by
  obtain ⟨d1,d2,d3⟩ := shape_disjoint n
  have f1 : (one n).Finite := (finite _).image _
  have f2 : (two n).Finite := (finite _).image _
  have f3 : (equal n).Finite := (finite _).image _
  have f4 : (mix n).Finite := (finite _).image _
  rw [split_shapes,Set.ncard_union_eq d1 f1 (f2.union (f3.union f4)),
    Set.ncard_union_eq d2 f2 (f3.union f4),Set.ncard_union_eq d3 f3 f4]
  unfold one two equal mix
  rw [Set.ncard_image_of_injective _ (append_injective _ _),
    Set.ncard_image_of_injective _ (append_injective _ _),
    Set.ncard_image_of_injective _ (append_injective _ _),
    Set.ncard_image_of_injective _ (mix_injective _)]
  omega


/-- A periodic correction of period three to three quarters of 2^m.
The shift by two removes natural-number division from the identity. -/
theorem closed (n : ℕ) :
    (covered (n+2)).ncard + 1 = 3*2^n + if n%3=2 then 3 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|_|k
    · rw [small_count (by decide),catalan_eq_centralBinom_div]
      decide +kernel
    · rw [small_count (by decide),catalan_eq_centralBinom_div]
      decide +kernel
    · rw [small_count (by decide),catalan_eq_centralBinom_div]
      decide +kernel
    · have a := ih k (by omega)
      have b := ih (k+1) (by omega)
      have c := ih (k+2) (by omega)
      change (covered (k+5)).ncard + 1 = 3*2^(k+3) + if (k+3)%3=2 then 3 else 0
      rw [recurrence]
      rw [show k+1+2=k+3 by omega] at b
      rw [show k+2+2=k+4 by omega] at c
      simp only [pow_succ] at b c ⊢
      split_ifs at a b c ⊢ <;> omega

theorem closed_at {m : ℕ} (hm : 2 ≤ m) :
    (covered m).ncard + 1 = 3*2^(m-2) + if m%3=1 then 3 else 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  rw [closed,Nat.add_sub_cancel]
  split_ifs <;> omega

end WordBases.Pieces
