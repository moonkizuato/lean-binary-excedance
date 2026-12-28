module

public import SequenceProofs.Difference

/-!
# The leading-bit recurrence for A329369

The identity is proved at every integer z. Write X f(z) = z f(z) and
D f(z) = (z+1) f(z+1) - z f(z). A leading zero acts by X, a leading one
by D. Passing D through a zero uses D X = X D + D + X.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Moving a leading one through the word gives one extra summand at
each zero. The empty word and words with leading zeros are included. -/
theorem leading_identity {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (z : ℤ) :
    (z+1) * exactPoly w s (z+1) - z * exactPoly w s z =
      (1 + ↑(range w \ s).card) * exactPoly w s z +
        ∑ i ∈ range w \ s, exactPoly w (insert i s) z := by
  induction w generalizing s z with
  | zero =>
    have he : s = ∅ := by simpa using hs
    simp [he]
  | succ w ih =>
    by_cases hw : w ∈ s
    · -- The current top bit is a one, so the two differences commute.
      let t := s.erase w
      have ht : t ⊆ range w := by
        intro i hi
        obtain ⟨hne,hin⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (mem_range_succ_iff.mp (hs hin)) hne)
      have he : s = insert w t := (insert_erase hw).symm
      have hd : range (w+1) \ s = range w \ t := by
        rw [he, range_add_one, insert_sdiff_insert, sdiff_insert_of_notMem notMem_range_self]
      have hsum : (∑ i ∈ range w \ t, exactPoly (w+1) (insert i (insert w t)) z) =
          (z+1) * (∑ i ∈ range w \ t, exactPoly w (insert i t) (z+1)) -
          z * ∑ i ∈ range w \ t, exactPoly w (insert i t) z := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro i hi
        rw [insert_comm]
        exact exactPoly_top (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, ht⟩) z
      rw [hd, he, hsum, exactPoly_top ht, exactPoly_top ht,
          eq_sub_of_add_eq' (ih ht (z+1)).symm, eq_sub_of_add_eq' (ih ht z).symm]
      ring
    · -- A new zero contributes both the unchanged and the flipped word.
      have ht : s ⊆ range w := by
        intro i hi
        exact mem_range.mpr (lt_of_le_of_ne (mem_range_succ_iff.mp (hs hi))
          (by intro he; exact hw (he ▸ hi)))
      have hd : range (w+1) \ s = insert w (range w \ s) := by
        rw [range_add_one, insert_sdiff_of_notMem _ hw]
      have hn : w ∉ range w \ s := notMem_mono sdiff_subset notMem_range_self
      have hsum : (∑ i ∈ range w \ s, exactPoly (w+1) (insert i s) z) =
          z * ∑ i ∈ range w \ s, exactPoly w (insert i s) z := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        exact exactPoly_pad (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, ht⟩) z
      rw [hd, card_insert_of_notMem hn, Nat.cast_succ, sum_insert hn, hsum,
        exactPoly_pad ht, exactPoly_pad ht, exactPoly_top ht, eq_sub_of_add_eq' (ih ht z).symm]
      ring

/-- The support-set form at z = 1. -/
theorem count_top {w : ℕ} {s : Finset ℕ} (hs : s ⊆ range w) :
    countAt (w+1) (insert w s) =
      (1 + (range w \ s).card) * countAt w s +
        ∑ i ∈ range w \ s, countAt w (insert i s) := by
  have hb : insert w s ⊆ range (w+1) :=
    insert_subset_iff.mpr ⟨self_mem_range_succ _, hs.trans (range_mono (Nat.le_succ w))⟩
  apply Int.ofNat_inj.mp
  rw [← exactPoly_one hb, exactPoly_top hs, leading_identity hs,
    Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum, exactPoly_one hs]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  exact exactPoly_one (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, hs⟩)

/-- An arithmetic form useful for computation, with all the zeros visible. -/
theorem a329369_top {w x : ℕ} (hx : x < 2 ^ w) :
    a329369 (2^w + x) =
      (1 + (range w \ support x).card) * a329369 x +
        ∑ i ∈ range w \ support x, a329369 (x + 2 ^ i) := by
  have htop : 2^w + x < 2^(w+1) := by rw [pow_succ]; omega
  rw [← width_independent htop, top_support hx, count_top (support_subset hx),
    width_independent hx]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have he := support_insert hn
  have hs : support (x + 2^i) ⊆ range w := by
    rw [he]
    exact insert_subset_iff.mpr ⟨hi, support_subset hx⟩
  have hb := encode_lt hs
  rw [encode_support] at hb
  rw [← he, width_independent hb]

/-- A023416, with a single zero digit at n = 0. -/
def zeros (n : ℕ) : ℕ := if n = 0 then 1 else n.size - wt n

theorem zeros_eq {n : ℕ} (hn : 0 < n) :
    zeros n = (range (Nat.log 2 n) \ support (low n)).card := by
  have hs : support (low n) ⊆ range (Nat.log 2 n) := support_subset (low_lt hn)
  have hm : support n = insert (Nat.log 2 n) (support (low n)) := support_decomp hn
  rw [zeros, ite_eq_right hn.ne', size_of_pos hn, wt, hm,
    card_insert_of_notMem (notMem_mono hs notMem_range_self), card_sdiff_of_subset hs,
    card_range]
  omega

/-- A329369, Formula Conjecture 2, June 23, 2021. The printed condition
is n > 1. The identity also holds at n = 1. -/
theorem a329369_zero_bit_recurrence {n : ℕ} (hn : 0 < n) :
    a329369 n = (1 + zeros n) * a329369 (low n) +
      ∑ i ∈ range (Nat.log 2 n),
        (1 - n / 2^i % 2) * a329369 (low n + 2^i * (1 - n / 2^i % 2)) := by
  have h := a329369_top (low_lt hn)
  rw [low_decomp hn] at h
  rw [h, zeros_eq hn]
  unfold low
  congr 1
  rw [sdiff_eq_filter, sum_filter]
  refine sum_congr rfl ?_
  intro i hi
  have hbit : i ∈ support (low n) ↔ n / 2^i % 2 = 1 := by
    rw [← mem_support_iff, support_decomp hn, mem_insert]
    simp [low, (mem_range.mp hi).ne]
  change (if i ∉ support (low n) then a329369 (low n + 2^i) else 0) = _
  rcases Nat.mod_two_eq_zero_or_one (n / 2^i) with hz | hz <;>
    simp only [hbit, hz] <;> simp [low]

end SequenceProofs
