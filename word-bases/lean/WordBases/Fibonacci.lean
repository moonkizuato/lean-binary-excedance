module
public import WordBases.Tiles
public import Mathlib.Data.Nat.Fib.Basic

/-! Enumerating the unordered bases with a tiled weight profile. -/
@[expose] public section
namespace WordBases
namespace Tiles
open SequenceProofs Finset Tail

def addOne (n : ℕ) (S : Finset ℕ) : Finset ℕ := insert (2^n-1) S
def addTwo (n : ℕ) (S : Finset ℕ) : Finset ℕ := insert (2^(n+1)-1) (insert (bent n) S)

def lists : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | 1 => {{0}}
  | n+2 => ((lists (n+1)).image (addOne (n+1))) ∪ ((lists n).image (addTwo n))

variable {m : ℕ} {S : Finset ℕ}

private theorem extend_one (h : S ∈ lists m) : addOne m S ∈ lists (m+1) := by
  cases m with
  | zero =>
    have : S=∅ := by simpa only [lists,mem_singleton] using h
    rw [this]
    decide +kernel
  | succ m =>
    rw [lists]
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨S,h,rfl⟩))

private theorem extend_two (h : S ∈ lists m) : addTwo m S ∈ lists (m+2) := by
  rw [lists]
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨S,h,rfl⟩))

private theorem listed {X : Fin m → ℕ} (h : Tiled X) (u : Sharp.IsUnitFamily X) :
    codes X ∈ lists m := by
  induction h with
  | empty X => simp [lists,codes]
  | @single n X x old a ih =>
    obtain ⟨v,hx⟩ := (one_iff X (tiled_bound old) a).mp u
    rw [one_codes,hx]
    exact extend_one (ih v)
  | @pair n X x y old a b ih =>
    obtain ⟨v,hx⟩ := (two_iff X (tiled_bound old) a b).mp u
    rw [two_codes]
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact extend_two (ih v)
    · rw [insert_comm]
      exact extend_two (ih v)

private def realized (m : ℕ) (S : Finset ℕ) :=
  ∃ X : Fin m → ℕ, Tiled X ∧ Sharp.IsUnitFamily X ∧ S = codes X

private theorem realize_one (h : realized m S) : realized (m+1) (addOne m S) := by
  obtain ⟨X,t,u,rfl⟩ := h
  exact ⟨_,.single t (wt_mersenne _),(one_iff X u.1 (wt_mersenne _)).mpr ⟨u,rfl⟩,
    (one_codes X _).symm⟩

private theorem realize_two (h : realized m S) : realized (m+2) (addTwo m S) := by
  obtain ⟨X,t,u,rfl⟩ := h
  exact ⟨_,.pair t (wt_mersenne _) (bent_spec m).1,
    (two_iff X u.1 (wt_mersenne _) (bent_spec m).1).mpr ⟨u,Or.inl ⟨rfl,rfl⟩⟩,
    (two_codes X _ _).symm⟩

private theorem realize_empty : realized 0 ∅ := by
  exact ⟨fun _ => 0,.empty _,⟨fun i => Fin.elim0 i,by rw [Matrix.det_fin_zero,one_pow]⟩,
    by simp [codes]⟩

private theorem realize (h : S ∈ lists m) : realized m S := by
  induction m using Nat.twoStepInduction generalizing S with
  | zero =>
    have : S=∅ := by simpa only [lists,mem_singleton] using h
    rw [this]; exact realize_empty
  | one =>
    have : S={0} := by simpa only [lists,mem_singleton] using h
    rw [this]; exact realize_one realize_empty
  | more n ih ih' =>
    rw [lists,mem_union] at h
    rcases h with h|h
    · obtain ⟨T,t,rfl⟩ := mem_image.mp h
      exact realize_one (ih' t)
    · obtain ⟨T,t,rfl⟩ := mem_image.mp h
      exact realize_two (ih t)

/-- Exact membership in the recursive list for every arity. -/
theorem mem_lists :
    S ∈ lists m ↔ ∃ X : Fin m → ℕ, Tiled X ∧ Sharp.IsUnitFamily X ∧ S = codes X := by
  refine ⟨realize,?_⟩
  rintro ⟨X,t,u,rfl⟩
  exact listed t u

private theorem small (h : S ∈ lists m) {x : ℕ} (hx : x ∈ S) : wt x < m := by
  obtain ⟨X,_,u,rfl⟩ := realize h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact u.1 i

private theorem absent (h : S ∈ lists m) {x : ℕ} (hx : m ≤ wt x) : x ∉ S :=
  fun hm => (small h hm).not_ge hx

private theorem distinct (m : ℕ) : bent m ≠ 2^(m+1)-1 := by
  intro e
  have h := (bent_spec m).2.1
  rw [e,(pure_spec _).1] at h
  omega

private theorem undo_one (h : S ∈ lists m) : (addOne m S).erase (2^m-1) = S := by
  rw [addOne,erase_insert (absent h (wt_mersenne m).ge)]

private theorem undo_two (h : S ∈ lists m) :
    ((addTwo m S).erase (2^(m+1)-1)).erase (bent m) = S := by
  have a : 2^(m+1)-1 ∉ insert (bent m) S := by
    rw [mem_insert]
    exact not_or.mpr ⟨(distinct m).symm,absent h (by rw [wt_mersenne];omega)⟩
  rw [addTwo,erase_insert a,erase_insert (absent h (by rw [(bent_spec m).1];omega))]

private theorem separate (m : ℕ) :
    Disjoint ((lists (m+1)).image (addOne (m+1))) ((lists m).image (addTwo m)) := by
  refine disjoint_left.mpr ?_
  intro U u v
  obtain ⟨S,h,rfl⟩ := mem_image.mp u
  obtain ⟨T,_,e⟩ := mem_image.mp v
  have hb : bent m ∈ addOne (m+1) S := by rw [← e]; simp [addTwo]
  rw [addOne,mem_insert] at hb
  exact hb.elim (distinct m) (absent h (bent_spec m).1.ge)

private theorem count_step (m : ℕ) :
    #(lists (m+2)) = #(lists (m+1)) + #(lists m) := by
  have a : Set.InjOn (addOne (m+1)) ↑(lists (m+1)) := by
    intro S h T g e
    rw [← undo_one h,e,undo_one g]
  have b : Set.InjOn (addTwo m) ↑(lists m) := by
    intro S h T g e
    rw [← undo_two h,e,undo_two g]
  rw [lists,card_union_of_disjoint (separate m),card_image_iff.mpr a,card_image_iff.mpr b]

theorem lists_card (m : ℕ) : #(lists m) = Nat.fib (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lists]
  | one => simp [lists]
  | more n ih ih' =>
    rw [count_step,ih',ih,Nat.fib_add_two (n:=n+1),add_comm]

/-- Fib(m+1) is the number of unordered bases that admit such a profile. -/
theorem count (m : ℕ) :
    {S : Finset ℕ | ∃ X : Fin m → ℕ, Tiled X ∧ Sharp.IsUnitFamily X ∧
      S = codes X}.ncard = Nat.fib (m+1) := by
  have e : {S : Finset ℕ | ∃ X : Fin m → ℕ, Tiled X ∧ Sharp.IsUnitFamily X ∧
      S = codes X} = ↑(lists m) := by
    ext S
    exact mem_lists.symm
  rw [e,Set.ncard_coe_finset,lists_card]

end Tiles
end WordBases
