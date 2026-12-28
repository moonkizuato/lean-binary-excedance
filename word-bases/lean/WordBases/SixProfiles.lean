module
public import WordBases.Gap

/-! Counting the profiles with six solutions and the complementary profiles
with at least seven. No arity-four census hypothesis is used. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open Finset Profiles
open scoped ENat
variable {m n : ℕ} {b : Fin m → ℕ}

def lists : (m : ℕ) → Finset (Fin m → ℕ)
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | 3 => {![1,2,2]}
  | n+4 => ((lists (n+3)).image (fun b => extend b 1)) ∪
           ((lists (n+2)).image (fun b => extend b 2))

private theorem length (h : SixShape b) : 3 ≤ m := by
  induction h with
  | start => exact le_rfl
  | more _ _ ih => omega

private theorem mem_one (h : b ∈ lists m) (lo : 3 ≤ m) : extend b 1 ∈ lists (m+1) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_comm] at e
  subst m
  rw [lists]
  exact mem_union.mpr (Or.inl (mem_image.mpr ⟨b,h,rfl⟩))

private theorem mem_two (h : b ∈ lists m) (lo : 3 ≤ m) : extend b 2 ∈ lists (m+2) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [Nat.add_comm] at e
  subst m
  rw [lists]
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨b,h,rfl⟩))

theorem SixShape.listed (h : SixShape b) : b ∈ lists m := by
  induction h with
  | start => rw [lists]; exact mem_singleton_self _
  | more old hn ih =>
    rcases hn with rfl|rfl
    · exact mem_one ih (length old)
    · exact mem_two ih (length old)

theorem mem_lists : b ∈ lists m ↔ SixShape b := by
  refine ⟨fun h => ?_,SixShape.listed⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _|_|_|_|n
    · simp [lists] at h
    · simp [lists] at h
    · simp [lists] at h
    · rw [lists,mem_singleton] at h
      rw [h]
      exact .start
    · rw [lists,mem_union] at h
      rcases h with h|h
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact .more (ih _ (by omega) ha) (Or.inl rfl)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact .more (ih _ (by omega) ha) (Or.inr rfl)

private theorem injective (m n : ℕ) : Function.Injective (fun b : Fin m → ℕ => extend b n) := by
  intro b c e
  funext i
  have h := congrFun e (i.castAdd n)
  simp only [extend,Fin.append_left] at h
  exact h

private theorem disjoint (m : ℕ) :
    Disjoint ((lists (m+3)).image (fun b => extend b 1))
      ((lists (m+2)).image (fun b => extend b 2)) := by
  refine disjoint_left.mpr ?_
  intro c h g
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,e⟩ := mem_image.mp g
  have l := ((mem_lists.mp ha).spec.1.2 (Fin.last (m+2))).2
  have r := congrFun e (Fin.natAdd (m+2) (0 : Fin 2))
  change extend b 2 (Fin.natAdd (m+2) (0 : Fin 2)) =
    extend a 1 ((Fin.last (m+2)).castAdd 1) at r
  rw [extend,extend,Fin.append_right,Fin.append_left] at r
  omega

private theorem recurrence (m : ℕ) :
    #(lists (m+4)) = #(lists (m+3)) + #(lists (m+2)) := by
  rw [lists,card_union_of_disjoint (disjoint m),card_image_of_injective _ (injective _ _),
    card_image_of_injective _ (injective _ _)]

theorem lists_card (m : ℕ) : #(lists m) = Nat.fib (m-2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _|_|_|_|n
    · simp [lists]
    · simp [lists]
    · simp [lists]
    · simp [lists]
    · rw [recurrence,ih _ (by omega),ih _ (by omega)]
      change Nat.fib (n+1) + Nat.fib n = Nat.fib (n+2)
      rw [Nat.fib_add_two,add_comm]

def sixLists (m : ℕ) := {b : Fin m → ℕ | b ∈ actual m ∧ (fiber b).encard=6}

theorem sixLists_eq (m : ℕ) : sixLists m = ↑(lists m) := by
  ext b
  change b ∈ actual m ∧ (fiber b).encard=6 ↔ b ∈ lists m
  rw [mem_lists]
  refine ⟨fun h => (six_iff h.1).mp h.2,fun h => ⟨?_,h.spec.2.1⟩⟩
  rw [actual_eq]
  exact h.spec.1

/-- The second Fibonacci term, valid also at arities less than three. -/
theorem six_count (m : ℕ) : (sixLists m).ncard = Nat.fib (m-2) := by
  rw [sixLists_eq,Set.ncard_coe_finset,lists_card]

/-- This counts sorted weight profiles, including those with infinitely many bases. -/
theorem seven_count (m : ℕ) :
    {b : Fin m → ℕ | b ∈ actual m ∧ 7 ≤ (fiber b).encard}.ncard =
      catalan m - Nat.fib (m+1) - Nat.fib (m-2) := by
  have sub : sixLists m ⊆ actual m \ uniqueLists m := by
    intro b h
    refine ⟨h.1,fun p => ?_⟩
    have t := (singleton_iff h.1).mpr p.2
    rw [h.2] at t
    norm_num at t
  have fin : (sixLists m).Finite := by rw [sixLists_eq]; exact finite_toSet _
  have equal : {b : Fin m → ℕ | b ∈ actual m ∧ 7 ≤ (fiber b).encard} =
      (actual m \ uniqueLists m) \ sixLists m := by
    ext b
    constructor
    · rintro ⟨h,p⟩
      refine ⟨⟨h,fun a => ?_⟩,fun t => ?_⟩
      · rw [(singleton_iff h).mpr a.2] at p
        norm_num at p
      · rw [t.2] at p
        norm_num at p
    · rintro ⟨⟨h,r⟩,q⟩
      refine ⟨h,?_⟩
      rcases gap h with t|t|t
      · exact (r ⟨h,(singleton_iff h).mp t⟩).elim
      · exact (q ⟨h,t⟩).elim
      · exact t
  rw [equal,Set.ncard_sdiff sub fin,Profiles.multiple_count,six_count]

end Multiplicity
end WordBases
