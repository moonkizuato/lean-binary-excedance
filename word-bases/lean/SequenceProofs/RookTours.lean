module

public import SequenceProofs.VisitOrder
public import SequenceProofs.Suffix

/-!
# A329369, the biased-rook interpretation in Comment 1

A visit order is a permutation list of all cells, written in chronological
order. A black cell must be followed by a move to the right and a white
cell by a move to the left, except that the final cell must be white.
The bijection with the drop-set model preserves each departure cell.
-/

@[expose] public section

open Finset Equiv

namespace SequenceProofs
namespace Tours

/-- Cells are numbered from the right, so black cells are the one-bits
of 2*n. The last clause specifies both possible directions explicitly. -/
def legal (black : Finset ℕ) : List ℕ → Prop
  | [] => True
  | [x] => x ∉ black
  | x::y::l => (if x ∈ black then y < x else x < y) ∧ legal black (y::l)

theorem downs_mem {a : ℕ} {l : List ℕ} (h : a ∈ downs l) : a ∈ l := by
  induction l with
  | nil => simp [downs] at h
  | cons x l ih =>
    rw [downs] at h
    split at h
    · exact List.mem_cons.mpr ((mem_insert.mp h).imp_right ih)
    · exact List.mem_cons_of_mem x (ih h)

theorem legal_iff (s : Finset ℕ) (l : List ℕ) (hd : l.Nodup) :
    legal s l ↔ ∀ a ∈ l, a ∈ downs l ↔ a ∈ s := by
  induction l with
  | nil => simp [legal]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hu : x ∉ downs l := fun h => hx (downs_mem h)
    cases l with
    | nil => simp [legal, downs]
    | cons y l =>
      have hxy : x ≠ y := fun h => hx (by simp [h])
      have he (a : ℕ) (ha : a ∈ y::l) : a ∈ downs (x::y::l) ↔ a ∈ downs (y::l) := by
        have hne : a ≠ x := by intro h; exact hx (h ▸ ha)
        rw [downs]
        split <;> simp [hne]
      rw [legal, ih ht]
      conv_rhs => rw [List.forall_mem_cons]
      have hh : x ∈ downs (x::y::l) ↔ y < x := by
        rw [downs, List.headD_cons]
        by_cases h : y < x <;> simp [h, hu]
      rw [hh]
      refine and_congr ?_ (forall_congr' fun a => forall_congr' fun ha => by rw [he a ha])
      by_cases h : x ∈ s <;> simp [h]
      omega

/-- The actual labels of strict drops, including all slots. -/
def strictDrops {m : ℕ} (p : Perm (Fin m)) : Finset ℕ :=
  (univ.filter (fun i : Fin m => p i < i)).image Fin.val

theorem strict_insert {m : ℕ} (j : Fin (m+1)) (p : Perm (Fin m)) :
    strictDrops (insertMin (j,p)) = newDowns j (strictDrops p) := by
  ext a
  have he : a ∈ newDowns j (strictDrops p) ↔
      (a = j.val ∧ j.val ≠ 0) ∨ a ∈ (strictDrops p).image Nat.succ := by
    rw [newDowns]
    split <;> simp_all
  rw [he]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have ht := (mem_filter.mp hi).2
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ht).elim
    | succ i =>
      rw [insertMin_apply] at ht
      split at ht
      · rename_i h
        left
        subst j
        exact ⟨rfl, Nat.succ_ne_zero _⟩
      · exact Or.inr (mem_image.mpr ⟨i.val,
          mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Fin.succ_lt_succ_iff.mp ht⟩, rfl⟩, rfl⟩)
  · rintro (⟨rfl,hj⟩|h)
    · cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ i => exact mem_image.mpr ⟨i.succ, mem_filter.mpr
          ⟨mem_univ _, by simp [insertMin_apply]⟩, rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨i.succ, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [insertMin_apply]
      split
      · exact Fin.succ_pos _
      · exact Fin.succ_lt_succ_iff.mpr (mem_filter.mp hi).2

theorem downs_visits (m : ℕ) (p : Perm (Fin m)) :
    downs (visits m p) = strictDrops p := by
  induction m with
  | zero =>
    ext a
    simp [visits, downs, strictDrops]
  | succ m ih =>
    obtain ⟨⟨j,q⟩,rfl⟩ := insertMin.surjective p
    rw [visits_insert, (plug_facts (visits_perm m q) j).2.2.2, ih, strict_insert]

theorem strict_eq {w : ℕ} (p : Perm (Fin (w+1))) :
    strictDrops p = (drops p).image Nat.succ := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ (mem_filter.mp hi).2).elim
    | succ i =>
      exact mem_image.mpr ⟨i.val, mem_image.mpr ⟨i, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩, rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i.succ, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩

theorem legal_visits {n w : ℕ} (hn : n < 2^w) (p : Perm (Fin (w+1))) :
    legal (support (2*n)) (visits (w+1) p) ↔ drops p = support n := by
  have hp := visits_perm (w+1) p
  have hs : support (2*n) ⊆ range (w+1) := support_subset (by rw [pow_succ]; omega)
  rw [legal_iff _ _ (hp.nodup_iff.mpr List.nodup_range)]
  constructor
  · intro h
    apply image_injective Nat.succ_injective
    rw [← strict_eq, ← downs_visits, ← support_even]
    ext a
    constructor
    · intro ha
      exact (h a (downs_mem ha)).mp ha
    · intro ha
      exact (h a (hp.mem_iff.mpr (List.mem_range.mpr (mem_range.mp (hs ha))))).mpr ha
  · intro h a _
    rw [downs_visits, strict_eq, h, support_even]

noncomputable def tourCount (w n : ℕ) : ℕ := by
  classical
  exact #((orders (w+1)).filter (legal (support (2*n))))

/-- Any fixed width containing the bits works. At n.size the board has
the ordinary binary digits of 2*n, with a single white cell at zero. -/
theorem a329369_rook {n w : ℕ} (hn : n < 2^w) : tourCount w n = a329369 n := by
  classical
  rw [tourCount, ← all_orders, filter_image, card_image_of_injective _ (visits_injective _),
    ← width_independent hn, countAt_drops]
  congr 1
  exact filter_congr fun p _ => legal_visits hn p

end Tours
end SequenceProofs
