module
public import WordBases.Prefix

/-! A six-row block with two independent zero runs before 111. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows
open Prefix

def anchors6 : Fin 5 → ℕ := ![11,22,45,61,62]

/-- Append 111 to any prefix. -/
def six (q : ℕ) := front anchors6 (8*q+7)

set_option maxHeartbeats 4000000 in
private theorem sampled_det (a : ℕ) (h : a = 7 ∨ a = 103 ∨ a = 199 ∨ a = 391) :
    volumeAt anchors6 a = -1 := by
  rcases h with rfl|rfl|rfl|rfl <;>
    rw [volumeAt, Matrix.det_succ_row_zero, Fin.sum_univ_six] <;>
    simp only [Matrix.det_succ_row_zero,Fin.sum_univ_five,Fin.sum_univ_four] <;>
    decide +kernel

private theorem six_free : Prefix.free anchors6 3 7 3 := by
  apply (window_iff anchors6 (show 7 < 2^3 by decide) 3 (show 2 ≤ 2 by decide)).mp
  intro j hj
  have w : wt 3 = 2 := by decide +kernel
  rw [w] at hj
  rw [works,unit_iff_blocks]
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  constructor
  · rcases e with rfl|rfl|rfl <;> decide +kernel
  · change (volumeAt anchors6 _)^2 = 1
    rw [sampled_det]
    · decide
    · rcases e with rfl|rfl|rfl <;> decide +kernel

theorem six_det {q : ℕ} (h : wt q ≤ 2) : (blockMatrix (six q)).det = -1 :=
  ((six_free q (by rwa [show wt 3 = 2 by decide +kernel])).2).trans
    (sampled_det _ (Or.inl rfl))

theorem six_iff (q : ℕ) : Sharp.IsUnitFamily (six q) ↔ wt q ≤ 2 := by
  constructor
  · intro h
    have eq : wt (8*q+7) = wt q+3 := by
      have e := Prefix.weight (r:=7) (s:=3) (by decide) q
      rw [show wt 7 = 3 by decide +kernel] at e
      exact e
    have hw : wt (8*q+7) < 6 := h.1 0
    omega
  · intro h
    exact (six_free q (by rwa [show wt 3 = 2 by decide +kernel])).1

theorem six_injective : Function.Injective (fun q => codes (six q)) := by
  intro q r e
  have mem : 8*q+7 ∈ codes (six r) := by
    change codes (six q) = codes (six r) at e
    rw [← e]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  cases i using Fin.cases with
  | zero =>
    change 8*r+7 = 8*q+7 at hi
    omega
  | succ i =>
    change anchors6 i = 8*q+7 at hi
    have e : anchors6 i % 8 ≠ 7 := by clear hi; revert i; decide
    omega

end WordBases
