module
public import WordBases.PathDistances

/-! Represent a partial injective increasing contraction by its sorted
domain and image. The points that move strictly right form an initial segment. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

structure Contraction (M : ℕ) (d e : Fin k → ℕ) : Prop where
  domain : StrictMono d
  image : StrictMono e
  dom : Bounded M d
  ran : Bounded M e
  short : ∀ i j, i≤j → d i+e j ≤ d j+e i

def RightAt (d e : Fin k → ℕ) (r : Fin (k+1)) :=
  ∀ i, d i < e i ↔ i.castSucc < r

theorem Contraction.index (h : Contraction M d e) : ∃ r, RightAt d e r := by
  let s := univ.filter fun i => e i≤d i
  by_cases a : s.Nonempty
  · let j := s.min' a
    have eq : e j≤d j := (mem_filter.mp (s.min'_mem a)).2
    refine ⟨j.castSucc,fun i => ⟨?_,?_⟩⟩
    · intro b
      by_contra! u
      have v : j ≤ i := by simpa using u
      have := h.short j i v
      omega
    intro b
    by_contra! u
    have v : j ≤ i := s.min'_le i (mem_filter.mpr ⟨mem_univ _,u⟩)
    exact (show i < j by simpa using b).not_ge v
  exact ⟨Fin.last k,fun i => iff_of_true
    (lt_of_not_ge fun l => a ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩) (Fin.castSucc_lt_last _)⟩

def rightCount (d e : Fin k → ℕ) := #(univ.filter fun i => d i < e i)

theorem RightAt.count (h : RightAt d e r) : rightCount d e=r.val := by
  let s := univ.filter fun i => d i < e i
  have eq : s.image Fin.castSucc=Iio r := by
    ext i
    rw [mem_image,mem_Iio]
    constructor
    · rintro ⟨j,b,rfl⟩
      exact (h j).mp (mem_filter.mp b).2
    intro lt
    obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr (lt.trans_le (Fin.le_last _)).ne
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(h j).mpr lt⟩,rfl⟩
  rw [← Fin.card_Iio,← eq,card_image_of_injective _ (Fin.castSucc_injective _)]
  rfl

theorem RightAt.unique {r' : Fin (k+1)} (h : RightAt d e r) (q : RightAt d e r') : r=r' :=
  Fin.ext (h.count.symm.trans q.count)

theorem first_at (p : Fin (k+1) → ℕ) : first p=p 0 := by simp [first]

theorem mono_first (h : Monotone g) (i : Fin k) : first g≤g i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => rw [first_at]; exact h (Fin.zero_le _)

theorem mono_before (h : Monotone g) {i : Fin k} (lt : i.castSucc < r) :
    g i≤before g r := by
  cases r using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ lt).elim
  | succ j =>
    rw [before,Fin.cons_succ]
    apply h
    simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at *
    omega

theorem before_mono (h : Monotone g) {i : Fin k} (le : r ≤ i.castSucc) :
    before g r≤g i := by
  cases r using Fin.cases with
  | zero => simp [before]
  | succ j =>
    rw [before,Fin.cons_succ]
    apply h
    simp only [Fin.le_def,Fin.val_castSucc,Fin.val_succ] at *
    omega

end WordBases.Pieces.WindowPoly.Path
