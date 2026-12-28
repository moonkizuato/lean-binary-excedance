module

public import SequenceProofs.Permutations
public import Mathlib.Data.List.Permutation

/-!
# Inserting the rightmost cell in the visit order

Number the cells from right to left, starting at zero. A move to the
right leaves a larger number for a smaller one. The set of its departure
cells is a set of descent tops of the visit list. A cell with no next
move is never a descent top.
-/

@[expose] public section

open Finset Equiv

namespace SequenceProofs
namespace Tours

def downs : List ℕ → Finset ℕ
  | [] => ∅
  | x::l => if l.headD x < x then insert x (downs l) else downs l

@[simp] theorem downs_front (l : List ℕ) : downs (0::l) = downs l := by simp [downs]

theorem downs_map (l : List ℕ) : downs (l.map Nat.succ) = (downs l).image Nat.succ := by
  induction l with
  | nil => simp [downs]
  | cons x l ih =>
    have h : (l.map Nat.succ).headD (x+1) = l.headD x + 1 := by cases l <;> rfl
    rw [List.map_cons, downs, downs, ih, h]
    simp
    split <;> simp

theorem downs_splice (a b : List ℕ) {x : ℕ} (hx : 0 < x) :
    downs (a ++ x::0::b) = insert x (downs (a ++ x::b)) := by
  induction a with
  | nil =>
    rw [List.nil_append, List.nil_append, downs, List.headD_cons, ite_eq_left hx,
      downs_front, downs]
    split <;> simp
  | cons y a ih =>
    have he : (a ++ x::0::b).headD y = (a ++ x::b).headD y := by cases a <;> rfl
    rw [List.cons_append, List.cons_append, downs, downs, he, ih]
    split
    · exact insert_comm _ _ _
    · rfl

/-- Insert 0 immediately after the unique occurrence of j. -/
def afterCell (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::l => if x = j then x::0::l else x::afterCell j l

def plug (j : ℕ) (l : List ℕ) : List ℕ :=
  if j = 0 then 0::l.map Nat.succ else afterCell j (l.map Nat.succ)

/-- The cell before 0. A visit starting at 0 returns the sentinel 0. -/
def beforeZero : ℕ → List ℕ → ℕ
  | last, [] => last
  | last, x::l => if x = 0 then last else beforeZero x l

theorem after_split {a : List ℕ} {j : ℕ} (h : j ∉ a) (b : List ℕ) :
    afterCell j (a ++ j::b) = a ++ j::0::b := by
  induction a with
  | nil => simp [afterCell]
  | cons x a ih =>
    simp only [List.mem_cons, not_or] at h
    simp [afterCell, Ne.symm h.1, ih h.2]

theorem before_splice (a b : List ℕ) {j : ℕ} (h : 0 < j) (ha : 0 ∉ a) (last : ℕ) :
    beforeZero last (a ++ j::0::b) = j := by
  induction a generalizing last with
  | nil => simp [beforeZero, h.ne']
  | cons x a ih =>
    simp only [List.mem_cons, not_or] at ha
    simp [beforeZero, Ne.symm ha.1, ih ha.2]

theorem erase_splice (a b : List ℕ) {j : ℕ} (h : 0 < j) (ha : 0 ∉ a) :
    (a ++ j::0::b).erase 0 = a ++ j::b := by
  rw [List.erase_append_right _ ha]
  simp [h.ne']

def newDowns (j : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if j = 0 then s.image Nat.succ else insert j (s.image Nat.succ)

theorem plug_facts {m : ℕ} {l : List ℕ} (hl : l.Perm (List.range m)) (j : Fin (m+1)) :
    (plug j l).Perm (List.range (m+1)) ∧
    beforeZero 0 (plug j l) = j ∧
    (plug j l).erase 0 = l.map Nat.succ ∧
    downs (plug j l) = newDowns j (downs l) := by
  have hp := (hl.map Nat.succ).cons 0
  rw [← List.range_succ_eq_map] at hp
  rw [plug, newDowns, ← downs_map]
  by_cases hj : j.val = 0
  · simp [hj, beforeZero, hp]
  rw [ite_eq_right hj, ite_eq_right hj]
  have hm : j.val ∈ l.map Nat.succ := by
    have ha := hp.mem_iff.mpr (List.mem_range.mpr j.isLt)
    exact (List.mem_cons.mp ha).resolve_left hj
  have hd := hp.nodup_iff.mpr List.nodup_range
  obtain ⟨a,b,h⟩ := List.mem_iff_append.mp hm
  rw [h] at hp hd ⊢
  have hné : j.val ∉ a := fun he =>
    (List.nodup_append.mp (List.nodup_cons.mp hd).2).2.2 _ he _ List.mem_cons_self rfl
  have ha : 0 ∉ a := fun he => (List.nodup_cons.mp hd).1 (List.mem_append_left _ he)
  rw [after_split hné, before_splice _ _ (Nat.pos_of_ne_zero hj) ha,
    erase_splice _ _ (Nat.pos_of_ne_zero hj) ha, downs_splice _ _ (Nat.pos_of_ne_zero hj)]
  refine ⟨?_,rfl,rfl,rfl⟩
  have hm : 0 ∈ a ++ j.val::0::b := by simp
  have ht := List.perm_cons_erase hm
  rw [erase_splice _ _ (Nat.pos_of_ne_zero hj) ha] at ht
  exact ht.trans hp

/-- Convert a permutation to a visit order by repeated minimum insertion. -/
def visits : (m : ℕ) → Perm (Fin m) → List ℕ
  | 0, _ => []
  | m+1, p =>
    let a := insertMin.symm p
    plug a.1 (visits m a.2)

theorem visits_insert {m : ℕ} (j : Fin (m+1)) (p : Perm (Fin m)) :
    visits (m+1) (insertMin (j,p)) = plug j (visits m p) := by
  rw [visits, Equiv.symm_apply_apply]

theorem visits_perm (m : ℕ) (p : Perm (Fin m)) : (visits m p).Perm (List.range m) := by
  induction m with
  | zero => simp [visits]
  | succ m ih =>
    obtain ⟨⟨j,q⟩,rfl⟩ := insertMin.surjective p
    rw [visits_insert]
    exact (plug_facts (ih q) j).1

theorem visits_injective (m : ℕ) : Function.Injective (visits m) := by
  induction m with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro p q he
    obtain ⟨⟨i,u⟩,rfl⟩ := insertMin.surjective p
    obtain ⟨⟨j,v⟩,rfl⟩ := insertMin.surjective q
    rw [visits_insert, visits_insert] at he
    obtain ⟨_,hu,hu',_⟩ := plug_facts (visits_perm m u) i
    obtain ⟨_,hv,hv',_⟩ := plug_facts (visits_perm m v) j
    have hij : i = j := Fin.ext (hu.symm.trans ((congrArg (beforeZero 0) he).trans hv))
    have hmv : (visits m u).map Nat.succ = (visits m v).map Nat.succ :=
      hu'.symm.trans ((congrArg (fun l => l.erase 0) he).trans hv')
    have huv : u = v := ih (by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Nat.pred) hmv)
    rw [hij, huv]

/-- All visits, without a distinguished starting cell. -/
def orders (m : ℕ) : Finset (List ℕ) := (List.range m).permutations.toFinset

theorem all_orders (m : ℕ) : univ.image (visits m) = orders m := by
  apply eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (visits_perm m p))
  · rw [card_image_of_injective _ (visits_injective m), card_univ, Fintype.card_perm,
      Fintype.card_fin, orders, List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]

end Tours
end SequenceProofs
