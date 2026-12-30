module
public import WordBases.FoldEndsBridge

/-! Factoring a three-site sum into two profiles and a middle transfer. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {l u h : ℕ}

def shape (l a u w h b k : ℕ) : List ℕ :=
  List.replicate l 0 ++ a :: (List.replicate u 0 ++ w ::
    (List.replicate h 0 ++ b :: List.replicate k 0))

def table (z : ℝ) (l k i j a b : ℕ) :=
  ∑ p ∈ antidiagonal a, border z l p *
    ∑ r ∈ antidiagonal b, bridge z i j p r * border z k r

theorem table_eq (z : ℝ) (ha : 0 < a) (hw : 0 < w) (hb : 0 < b)
    (left : l+1+u=i) (right : h+1+k=j) (e : a+w+b=(i+1+j)+(i+1+j)) :
    mass z (shape l a u w h b k) = table z l k i j a b := by
  rw [shape,mass_flow,zeros,zero_add,flow_transfer z _ _ _ _ ha,zero_add,zero_add,table]
  refine sum_congr rfl (fun p hp => ?_)
  rw [zeros,left,flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp hp]
  apply congrArg (border z l p * ·)
  have g : i+1+h+1+k=i+1+j := by omega
  rw [← back_sum z p rfl g e]
  refine sum_congr rfl (fun q hq => ?_)
  rw [zeros,last z hb (by rw [mem_antidiagonal.mp hq,e]) g]

theorem table_factor (z : ℝ) (l k : ℕ) (g : a ≤ i) (f : b ≤ j) :
    table z l k i j a b = z^2*frame z l a*frame z k b := by
  rw [table,frame,frame,mul_assoc (z^2),sum_mul_sum,mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  rw [mul_sum,mul_sum]
  have t := mem_antidiagonal.mp hp
  refine sum_congr rfl (fun r hr => ?_)
  have r' := mem_antidiagonal.mp hr
  rw [bridge_both z (by unfold ready;omega) (by unfold ready;omega)]
  ring

def challenger (i j : ℕ) := shape 0 i (i-1) (i+1+j+1) (j-1) j 0

theorem challenger_length (hi : 0 < i) (hj : 0 < j) :
    (challenger i j).length = i+1+j := by
  simp only [challenger,shape,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem challenger_mass (z : ℝ) (hi : 0 < i) (hj : 0 < j) :
    mass z (challenger i j) = z^2*rate z i*rate z j := by
  rw [challenger,table_eq z hi (by omega) hj (show 0+1+(i-1)=i by omega)
    (show j-1+1+0=j by omega) (by omega),table_factor z _ _ le_rfl le_rfl,
    frame,frame,border_sum z hi,border_sum z hj]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
