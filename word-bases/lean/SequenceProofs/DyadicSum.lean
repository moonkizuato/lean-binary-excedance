module

public import SequenceProofs.Binary

/-!
# Sums over binary words of a fixed width
-/

@[expose] public section

open Finset

namespace SequenceProofs

theorem split_pairs {R : Type} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (2*m), f i) =
      (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)), sum_range_succ (fun i => f (2*i+1))]
    ac_rfl

end SequenceProofs
