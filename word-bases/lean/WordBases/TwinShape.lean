module
public import WordBases.SingleSwaps

/-! In a piece with no internal cut, every submaximal relative weight
produces a swap at its own endpoint. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {m n : ℕ}

def Whole (c : Fin n → ℕ) := ∀ i, i.val+1<n → i.val<c i

theorem endpoint_cross {c : Fin n → ℕ} (g : Whole c) (a : ∀ j, j.val≤c j ∧ c j<n) (i : Fin n) (lo : c i+1<n) :
    Cross c i ⟨c i,by omega⟩ := by
  have v := g ⟨c i,by omega⟩ lo
  change c i < c ⟨c i,_⟩ at v
  have t := g i (by have := a i; omega)
  exact ⟨t,le_rfl,v⟩

theorem core_shape {c : Fin (n+2) → ℕ} (a : c ∈ Profiles.allowed (n+2))
    (g : Whole c) (two : (single m c).ncard=2) :
    c=twinProfile n ∧ 2≤n := by
  have nf : ¬Flat c := fun f => by
    have := (single_unique_iff m a.2).mpr f
    omega
  obtain ⟨i,j,hij⟩ := cross_of_not_flat a.1 nf
  have low : c 0+1<n+2 := by
    have := a.1 (Fin.zero_le i)
    have := hij.2.2
    have := a.2 j
    omega
  have u := endpoint_cross g a.2 0 low
  have top (t : Fin (n+1)) : c t.succ=n+1 := by
    have b := a.2 t.succ
    by_contra ne
    have v := endpoint_cross g a.2 t.succ (by omega)
    have e := (only_cross a.2 two u v).1
    exact (Fin.succ_ne_zero t) e.symm
  let z : Fin (n+1) := 0
  have zval : z.succ.val=1 := rfl
  have lo : 0<c 0 := g 0 (by simp)
  have w : Cross c 0 z.succ := ⟨Fin.succ_pos _,by omega,by rw [top];omega⟩
  have e := congrArg Fin.val (only_cross a.2 two u w).2
  change c 0=1 at e
  have eq : c=twinProfile n := by
    funext t
    cases t using Fin.cases with
    | zero => exact e
    | succ t => exact top t
  refine ⟨eq,?_⟩
  by_contra small
  have en : n=1 := by omega
  subst n
  rw [eq,twin_three] at two
  contradiction

/-- A single exceptional piece, possibly with constant pieces on either side.
The list lengths are part of the type. -/
inductive OneTwin : {n : ℕ} → (Fin n → ℕ) → Prop
  | core {p : ℕ} (big : 2≤p) : OneTwin (twinProfile p)
  | left {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
      (ok : a ∈ Profiles.allowed r) (f : Flat a) (t : OneTwin b) :
      OneTwin (joinLists a b)
  | right {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
      (t : OneTwin a) (ok : b ∈ Profiles.allowed s) (f : Flat b) :
      OneTwin (joinLists a b)

theorem whole_two {c : Fin n → ℕ} (a : c ∈ Profiles.allowed n)
    (g : Whole c) (two : (single m c).ncard=2) : OneTwin c := by
  have nf : ¬Flat c := fun f => by
    have := (single_unique_iff m a.2).mpr f
    omega
  obtain ⟨i,j,cross⟩ := cross_of_not_flat a.1 nf
  have t := cross.1
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => omega
  | p+2 =>
    obtain ⟨eq,hi⟩ := core_shape a g two
    rw [eq]
    exact OneTwin.core hi

end WordBases.Pieces.WindowPoly
