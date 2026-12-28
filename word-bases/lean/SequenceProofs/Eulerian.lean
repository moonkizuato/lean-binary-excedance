module

public import SequenceProofs.ZeroBits
public import SequenceProofs.LevelTriangle

/-!
# A329369, Conjecture 7

Group exact excedance counts by the cardinality of their masks.
The double sum counts the ways to mark one of the k+1 chosen bits.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Eulerian

/-- The recurrence of A008292, with both indices shifted by one.
Eulerian s k counts permutations on s+1 letters with k excedances. -/
def eul : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | s+1, k+1 => (k+2)*eul s (k+1) + (s+1-k)*eul s k

def a008292 (n k : ℕ) : ℕ :=
  if n = 0 ∨ k = 0 then 0 else eul (n-1) (k-1)

def hist (s k : ℕ) : ℕ := ∑ t ∈ powersetCard k (range s), countAt s t

theorem hist_sum (s k : ℕ) :
    hist s k = ∑ n ∈ range (2^s), if wt n = k then a329369 n else 0 := by
  rw [hist, ← sum_filter]
  refine sum_bij' (fun t _ => encode t) (fun n _ => support n) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (encode_lt ha), by simpa [wt] using hb⟩
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact mem_powersetCard.mpr ⟨support_subset (mem_range.mp ha), hb⟩
  · exact fun t _ => support_encode t
  · exact fun n _ => encode_support n
  · intro t ht
    simpa only [support_encode] using width_independent (encode_lt (mem_powersetCard.mp ht).1)

theorem marked (s k : ℕ) :
    (∑ t ∈ powersetCard k (range s), ∑ a ∈ range s \ t, countAt s (insert a t)) =
      (k+1) * hist s (k+1) := by
  have h : (k+1) * hist s (k+1) =
      ∑ t ∈ powersetCard (k+1) (range s), ∑ _a ∈ t, countAt s t := by
    rw [hist, mul_sum]
    refine sum_congr rfl ?_
    intro t ht
    rw [sum_const, (mem_powersetCard.mp ht).2, smul_eq_mul]
  rw [h, sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun y _ => ⟨y.1.erase y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,a⟩ ht
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at ht
    obtain ⟨⟨hs,hk⟩,ha,hna⟩ := ht
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha, hs⟩, by rw [card_insert_of_notMem hna, hk]⟩, mem_insert_self _ _⟩
  · rintro ⟨t,a⟩ ht
    simp only [mem_sigma, mem_powersetCard] at ht
    obtain ⟨⟨hs,hk⟩,ha⟩ := ht
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem ha, hk, Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs ha, notMem_erase _ _⟩⟩
  · rintro ⟨t,a⟩ ht
    simp only [mem_sigma, mem_sdiff] at ht
    simp [erase_insert ht.2.2]
  · rintro ⟨t,a⟩ ht
    simp only [mem_sigma] at ht
    simp [insert_erase ht.2]
  · intros; rfl

theorem hist_split (s k : ℕ) :
    hist (s+1) (k+1) = hist s (k+1) +
      ∑ t ∈ powersetCard k (range s), countAt (s+1) (insert s t) := by
  have hs {t : Finset ℕ} {r : ℕ} (ht : t ∈ powersetCard r (range s)) : s ∉ t :=
    notMem_mono (mem_powersetCard.mp ht).1 notMem_range_self
  have hd : Disjoint (powersetCard (k+1) (range s)) ((powersetCard k (range s)).image (insert s)) := by
    apply disjoint_left.mpr
    intro t ht h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hs ht (mem_insert_self _ _)
  rw [hist, range_add_one, powersetCard_succ_insert notMem_range_self, sum_union hd, sum_image]
  · congr 1
    refine sum_congr rfl ?_
    intro t ht
    have hl := encode_lt (mem_powersetCard.mp ht).1
    have hr := width_independent (hl.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    rw [← width_independent hl, support_encode] at hr
    exact hr
  · intro a ha b hb he
    have h := congrArg (fun t : Finset ℕ => t.erase s) he
    simpa only [erase_insert (hs ha), erase_insert (hs hb)] using h

theorem hist_step (s k : ℕ) :
    hist (s+1) (k+1) = (k+2)*hist s (k+1) + (s+1-k)*hist s k := by
  have h : (∑ t ∈ powersetCard k (range s), countAt (s+1) (insert s t)) =
      (s+1-k)*hist s k + (k+1)*hist s (k+1) := by
    rw [← marked, hist, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro t ht
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
    have hl := card_le_card hs
    rw [hk, card_range] at hl
    rw [count_top hs, card_sdiff_of_subset hs, card_range, hk,
      show 1+(s-k) = s+1-k by omega]
  rw [hist_split, h]
  ring

/-- Sum over the full interval 0 through 2^n-1, including empty classes. -/
theorem a329369_conjecture7 (n k : ℕ) :
    a008292 (n+1) (k+1) = ∑ i ∈ range (2^n), if wt i = k then a329369 i else 0 := by
  rw [← hist_sum]
  simp only [a008292, Nat.succ_ne_zero, or_self, ite_false, Nat.add_sub_cancel]
  induction n generalizing k with
  | zero =>
    rw [eul, hist_sum]
    simp [eq_comm]
  | succ n ih =>
    cases k with
    | zero =>
      have hw := width_independent (Nat.two_pow_pos (n+1))
      simp [eul, hist, show countAt (n+1) ∅ = 1 by simpa using hw]
    | succ k => rw [eul, hist_step, ih, ih]

end Eulerian
end SequenceProofs
