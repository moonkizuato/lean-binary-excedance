module

public import SequenceProofs.Concatenation

/-!
# Recovering a binary word from its two leading runs

For every word apart from the all-ones words, the leading run of ones,
the following nonempty run of zeros, and the remaining value t are
intrinsic. We express the suffix via two width-limited bit complements.
-/

@[expose] public section

namespace SequenceProofs
namespace Blocks

open RowPoly

/-- Complement within the shortest word. Only positive inputs are used
to match A035327, whose entry at 0 has a separate convention. -/
def flip (n : ℕ) : ℕ := 2^n.size - 1 - n

/-- A090996, the length of the first run of ones. -/
def ones (n : ℕ) : ℕ := n.size - (flip n).size

/-- A087734 for a word containing a zero. -/
def tail (n : ℕ) : ℕ := flip (flip n)

/-- A279209 for a word containing a zero and starting with one. -/
def gapLen (n : ℕ) : ℕ := (flip n).size - (tail n).size

/-- Write s ones, then g zeros, then the shortest representation of t. -/
def block (s g t : ℕ) : ℕ := 2^t.size * (2^g * (2^s-1)) + t

/-- A prefix of i ones immediately followed by the suffix. -/
def joined (i t : ℕ) : ℕ := 2^t.size * (2^i-1) + t

theorem flip_add (n : ℕ) : flip n + 1 + n = 2^n.size := by
  have := Nat.lt_size_self n
  unfold flip
  omega

theorem flip_smaller {n : ℕ} (hn : 0 < n) : (flip n).size < n.size := by
  have ht : 2 ^ (n.size-1) ≤ n := Nat.lt_size.mp (by
    have : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
    omega)
  have hd : n.size = n.size-1+1 := by
    have : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
    omega
  have h := flip_add n
  conv_rhs at h => rw [hd, pow_succ]
  have hl : (flip n).size ≤ n.size-1 := Nat.size_le.mpr (by omega)
  omega

theorem ones_word {n : ℕ} (h : flip n = 0) : n = 2^n.size - 1 := by
  have := flip_add n
  omega

theorem decompose {n : ℕ} (h : flip n ≠ 0) :
    0 < ones n ∧ 0 < gapLen n ∧ block (ones n) (gapLen n) (tail n) = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e, flip] at h)
  have h1 := flip_smaller hn
  have h2 := flip_smaller (Nat.pos_of_ne_zero h)
  change (tail n).size < (flip n).size at h2
  refine ⟨Nat.sub_pos_of_lt h1, Nat.sub_pos_of_lt h2, ?_⟩
  unfold block ones gapLen
  rw [← mul_assoc, mul_comm (2^(tail n).size), Nat.pow_sub_mul_pow 2 h2.le,
      Nat.mul_sub, mul_comm (2^(flip n).size), Nat.pow_sub_mul_pow 2 h1.le, mul_one]
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h1.le
  have hA := flip_add n
  have hB := flip_add (flip n)
  change tail n + 1 + flip n = 2^(flip n).size at hB
  omega

theorem pow_width (s : ℕ) : (2^s-1 : ℕ).size = s := by
  apply le_antisymm (Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))
  cases s with
  | zero => exact Nat.zero_le _
  | succ s =>
    apply Nat.lt_size.mpr
    rw [pow_succ]
    have := Nat.two_pow_pos s
    omega

theorem block_size {s : ℕ} (hs : 0 < s) (g t : ℕ) :
    (block s g t).size = s + g + t.size := by
  have hp := Nat.one_lt_two_pow (by omega : s ≠ 0)
  have hpos := Nat.sub_pos_of_lt hp
  have he := concat_size hpos (Nat.two_pow_pos g)
  rw [add_zero, pow_width] at he
  rw [block, concat_size (Nat.mul_pos (Nat.two_pow_pos _) hpos) (Nat.lt_size_self _), he]

theorem flip_block {s g : ℕ} (hs : 0 < s) (t : ℕ) :
    flip (block s g t) = 2^(g+t.size) - 1 - t := by
  rw [flip, block_size hs, block, ← mul_assoc, mul_comm (2^t.size), ← pow_add,
    Nat.mul_sub, mul_one, ← pow_add, show g+t.size+s = s+g+t.size by omega]
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show g + t.size ≤ s+g+t.size by omega)
  omega

theorem recover {s g : ℕ} (hs : 0 < s) (hg : 0 < g) (t : ℕ) :
    ones (block s g t) = s ∧ gapLen (block s g t) = g ∧ tail (block s g t) = t := by
  have hh : (flip (block s g t)).size = g+t.size := by
    rw [flip_block (g := g) hs t]
    apply le_antisymm (Nat.size_le.mpr (by have := Nat.two_pow_pos (g+t.size); omega))
    have he : g + t.size = (g + t.size - 1) + 1 := by omega
    have ht := Nat.lt_size_self t
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show t.size ≤ g+t.size-1 by omega)
    have hi : 2^(g+t.size-1) ≤ 2^(g+t.size)-1-t := by
      conv_rhs => rw [he, pow_succ]
      omega
    have := Nat.lt_size.mpr hi
    omega
  have ht : tail (block s g t) = t := by
    unfold tail
    rw [flip, hh, flip_block (g := g) hs]
    have := Nat.lt_size_self t
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t.size ≤ g+t.size by omega)
    omega
  rw [ones, gapLen, block_size hs, hh, ht]
  omega

theorem joined_lt {s g i : ℕ} (hs : 0 < s) (hg : 0 < g) (hi : i ≤ s) (t : ℕ) :
    joined i t < block s g t := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hp := Nat.one_lt_two_pow (by omega : s ≠ 0)
  have hq := Nat.one_lt_two_pow (by omega : g ≠ 0)
  have h := Nat.mul_lt_mul_of_pos_right hq (Nat.sub_pos_of_lt hp)
  rw [one_mul] at h
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

end Blocks
end SequenceProofs
