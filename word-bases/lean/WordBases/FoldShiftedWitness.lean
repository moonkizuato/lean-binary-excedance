module
public import WordBases.FoldShiftedRight

/-! An explicit word with two contributions from each boundary, in every prescribed rank at least two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def witness (d k m : ℕ) :=
  d :: gap d ((d+k+1) :: gap k (chain k m))

theorem witness_length (hd : 0 < d) (hk : 0 < k) (m : ℕ) :
    (witness d k m).length=d+k*(m+2)+1 := by
  rw [witness,List.length_cons,gap_size hd,List.length_cons,gap_size hk,
    chain_length hk,Nat.mul_succ k (m+1)]
  omega

theorem enter_chain (hz : 0 < z) (hk : 0 < k) (m : ℕ)
    {p : State} (hp : p ∈ antidiagonal d) :
    z^2*rate z k*((k:ℝ)*z^2)^(m+1) ≤
      flow z d p.1 p.2 ((d+k+1)::gap k (chain k m)) := by
  have f := mem_antidiagonal.mp hp
  rw [pow_succ' ((k:ℝ)*z^2) m,mul_left_comm (z^2*rate z k) ((k:ℝ)*z^2)]
  exact start_lower hz.le hk (by omega) (by omega) (by omega) (chain_lower hz hk m)

theorem witness_bound (hz : 0 < z) (hd : 0 < d) (hk : 0 < k) (m : ℕ) :
    z^2*(rate z d*rate z k*((k:ℝ)*z^2)^(m+1)) ≤ mass z (witness d k m) := by
  rw [witness,mass_flow,flow_transfer _ _ _ _ _ hd,Nat.zero_add,Nat.zero_add]
  rw [show z^2*(rate z d*rate z k*((k:ℝ)*z^2)^(m+1)) =
        rate z d*(z^2*rate z k*((k:ℝ)*z^2)^(m+1)) by ring,← border_sum z hd,sum_mul]
  refine sum_le_sum (fun p hp => ?_)
  rw [skip _ _ _ _ _ hd,zero_add]
  exact mul_le_mul_of_nonneg_left (enter_chain hz hk m hp) (border_nn hz ..)

theorem witness_rank (hz : 0 < z) (hd : 0 < d) (hk : 0 < k) (m : ℕ)
    (e : n=d+k*(m+1)+1) :
    rate z d*rate z k*((k:ℝ)*z^2)^m ≤ peak z n/z^2 := by
  have p := (peak_spec hz n).2.1
  rw [le_div_iff₀ (pow_pos hz 2),mul_comm _ (z^2)]
  cases m with
  | zero =>
    have f : d+1+k=n := by simpa [add_right_comm] using e.symm
    have t := p _ ((challenger_length hd hk).trans f)
    rwa [challenger_mass z hd hk,mul_assoc,← mul_one (rate z d * rate z k),← pow_zero ((k:ℝ)*z^2)] at t
  | succ m =>
    exact (witness_bound hz hd hk m).trans (p _ ((witness_length hd hk m).trans e.symm))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
