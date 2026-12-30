module
public import WordBases.FoldShiftedTriple

/-! A last pair of positive digits with exact right-hand contribution, followed backwards by equal gaps. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem final_pair (z : ℝ) (hk : 0 < k) (p : normal i k a b) :
    flow z i a b ((2*k+1) :: gap k [k]) = z^2*rate z k := by
  have g : i+k+1+0=i+1+k := by omega
  have s : a+b+(2*k+1)+k=(i+1+k)+(i+1+k) := by unfold normal at p;omega
  rw [flow_transfer z _ _ _ _ (by omega : 0 < 2*k+1)]
  calc
    _ = ∑ q ∈ antidiagonal (a+b+(2*k+1)), move z i (a,b) q *
        move z (i+k) q (i+1+k,i+1+k) := by
      refine sum_congr rfl (fun q hq => ?_)
      rw [skip _ _ _ _ _ hk]
      have e := SparseEnds.last z hk (by rw [mem_antidiagonal.mp hq,s] :
        q.1+q.2+k=(i+1+k)+(i+1+k)) g
      rw [show flow z (i+k) q.1 q.2 [k]=_ from e]
    _ = _ := by
      rw [back_sum z (a,b) rfl g s,← border_sum z hk,mul_sum]
      refine sum_congr rfl (fun q hq => ?_)
      have d := mem_antidiagonal.mp hq
      rw [bridge_both z (show ready i (a,b) from ⟨p.1,p.2.1⟩)
        (by unfold ready;omega : ready k q)]

def chain (k : ℕ) : ℕ → List ℕ
  | 0 => (2*k+1) :: gap k [k]
  | m+1 => 2*k :: gap k (chain k m)

theorem chain_length (hk : 0 < k) (m : ℕ) :
    (chain k m).length=k*(m+1)+1 := by
  induction m with
  | zero =>
    rw [chain,List.length_cons,gap_size hk,List.length_singleton]
    omega
  | succ m ih =>
    rw [chain,List.length_cons,gap_size hk,ih,Nat.mul_succ k (m+1)]
    omega

theorem chain_lower (hz : 0 < z) (hk : 0 < k) (m i a b : ℕ) (p : normal i k a b) :
    z^2*rate z k*((k:ℝ)*z^2)^m ≤ flow z i a b (chain k m) := by
  induction m generalizing i a b with
  | zero => rw [chain,final_pair z hk p,pow_zero,mul_one]
  | succ m ih =>
    rw [chain,pow_succ' ((k:ℝ)*z^2) m,mul_left_comm (z^2*rate z k) ((k:ℝ)*z^2)]
    exact start_lower hz.le hk p.1 p.2.1 p.split ih

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
