module
public import WordBases.VisibleSeeds
public import WordBases.VisibleBlocks

/-! An exact recurrence for the bounded count, with its true local
coefficients. The first two coefficients are forced to be one. -/
@[expose] public section
namespace WordBases.Pieces
open Multiplicity Profiles
variable {m n L : ℕ}

private theorem unique_prefix (m : ℕ) :
    ∃ b : Fin m → ℕ, b ∈ allowed m ∧ (fiber b).encard = 1 := by
  induction m with
  | zero =>
    let b := fun i : Fin 0 => i.val
    have h : b ∈ allowed 0 := ⟨fun {_ _} x => x, fun i => ⟨le_rfl,i.isLt⟩⟩
    refine ⟨b,h,(singleton_iff (by rw [actual_eq]; exact h)).mpr ?_⟩
    intro X Y _ _ _ _
    rw [Subsingleton.elim X Y]
  | succ m ih =>
    obtain ⟨b,h,e⟩ := ih
    exact ⟨extend b 1,extend_allowed h le_rfl,(extend_count h (.inl rfl)).trans e⟩

theorem forced_card (m : ℕ) (short : n=1 ∨ n=2) (len : m+n≤L) :
    (bounded m (fun _ : Fin n => m+n-1) L).ncard = 1 := by
  obtain ⟨b,h,e⟩ := unique_prefix m
  have g := product (b:=b) (c:=fun _ : Fin n => m+n-1)
    (fun i => (h.2 i).2) (fun _ => by omega) (fun _ => by omega)
  change (fiber (extend b n)).encard = _ at g
  rw [extend_count h short,e,one_mul] at g
  have y : (block m (fun _ : Fin n => m+n-1)).ncard = 1 := by
    rw [Set.ncard_def,← g]; rfl
  apply le_antisymm
  · refine le_trans ?_ y.le
    exact Set.ncard_le_ncard (fun _ a => a.1) (Set.finite_of_ncard_ne_zero (by omega))
  · rcases short with rfl|rfl
    · exact single_local m (by omega)
    · exact double_local m len

noncomputable def choices (j L : ℕ) :=
  (bounded j (same j) L).ncard + (bounded j (lower j) L).ncard

theorem all_pieces (n L : ℕ) :
    (visible (n+5) L).ncard =
    (visible (n+4) L).ncard * (bounded (n+4) (fun _ : Fin 1 => n+4) L).ncard +
    (visible (n+3) L).ncard * (bounded (n+3) (fun _ : Fin 2 => n+3+1) L).ncard +
    (visible (n+2) L).ncard * choices (n+2) L := by
  have a : (collection (one n) L).ncard =
      (visible (n+4) L).ncard * (bounded (n+4) (fun _ : Fin 1 => n+4) L).ncard :=
    visible_product (m:=n+4) (c:=fun _ : Fin 1 => n+4) L
      (fun _ => le_rfl) (fun _ => by omega)
      (fun _ h => h.eqTail (k:=1) (by omega) le_rfl (by decide))
  have b : (collection (two n) L).ncard =
      (visible (n+3) L).ncard * (bounded (n+3) (fun _ : Fin 2 => n+3+1) L).ncard :=
    visible_product (m:=n+3) (c:=fun _ : Fin 2 => n+3+1) L
      (fun _ => by omega) (fun _ => by omega)
      (fun _ h => h.eqTail (k:=2) (by omega) (by decide) (by decide))
  have c : (collection (equal n) L).ncard =
      (visible (n+2) L).ncard * (bounded (n+2) (same (n+2)) L).ncard :=
    visible_product (m:=n+2) (c:=same (n+2)) L
      (fun _ => by unfold same; omega) (fun _ => by unfold same; omega)
      (fun _ h => h.eqTail (k:=3) (by omega) (by decide) le_rfl)
  have d : (collection (mix n) L).ncard =
      (visible (n+2) L).ncard * (bounded (n+2) (lower (n+2)) L).ncard :=
    visible_product (m:=n+2) (c:=lower (n+2)) L
      (fun _ => by unfold lower; split <;> omega)
      (fun _ => by unfold lower; split <;> omega)
      (fun _ h => h.mixTail (by omega))
  rw [visible_split,a,b,c,d]
  rw [choices,Nat.mul_add]
  omega

theorem exact_step (n L : ℕ) (room : n+5≤L) :
    (visible (n+5) L).ncard = (visible (n+4) L).ncard + (visible (n+3) L).ncard +
      (visible (n+2) L).ncard * choices (n+2) L := by
  rw [all_pieces]
  have s : (bounded (n+4) (fun _ : Fin 1 => n+4) L).ncard = 1 :=
    forced_card (n+4) (.inl rfl) room
  have t : (bounded (n+3) (fun _ : Fin 2 => n+3+1) L).ncard = 1 :=
    forced_card (n+3) (.inr rfl) room
  rw [s,t,mul_one,mul_one]

private theorem visible_sub : visible m L ⊆ bases m := by
  rintro S ⟨_,_,_,⟨X,u,_,rfl⟩,_⟩
  exact ⟨X,u,rfl⟩

theorem exact_two (room : 7≤L) : (visible 2 L).ncard = 2 := by
  refine le_antisymm ?_ (initial_two.trans (visible_mono 2 room))
  let P : Set (Finset ℕ) := {{0,1},{1,2}}
  have inc : visible 2 L ⊆ P := by
    intro S h
    obtain ⟨X,u,rfl⟩ := visible_sub h
    have z : codes X = {X 0,X 1} := by ext x; simp [codes, Fin.exists_fin_succ,eq_comm]
    rw [z]
    rcases (WordBases.two_iff X).mp u with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] <;> simp [P, Finset.pair_comm]
  have card : P.ncard=2 := by
    unfold P
    rw [Set.ncard_pair (by decide)]
  exact (Set.ncard_le_ncard inc (Set.finite_of_ncard_ne_zero (by omega))).trans card.le

theorem exact_three (room : 8≤L) : (visible 3 L).ncard = 16 := by
  refine le_antisymm ?_ (initial_three.trans (visible_mono 3 room))
  have f := Set.finite_of_ncard_ne_zero (show (bases 3).ncard ≠ 0 by rw [all_three]; decide)
  exact (Set.ncard_le_ncard visible_sub f).trans all_three.le

end WordBases.Pieces
