module
public import WordBases.FoldQuartetOverlap

/-! Reverse the last step. The preceding state may be ready in both rows or ahead in one prescribed row. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def pairCost (z : ℝ) (i c : ℕ) (p : State) :=
  ∑ q ∈ antidiagonal c, bridge z i c p q * SparseEnds.border z 0 q

theorem pair_eq (z : ℝ) (hc : 0 < c) (hw : 0 < w)
    (e : p.1+p.2+w+c=(i+1+c)+(i+1+c)) :
    flow z i p.1 p.2 (w::gap c [c]) = pairCost z i c p := by
  have g : i+c+1+0=i+1+c := by omega
  rw [flow_transfer z _ _ _ _ hw,pairCost,← back_sum z p rfl g e]
  refine sum_congr rfl fun q hq => ?_
  rw [skip _ _ _ _ _ hc]
  have t := SparseEnds.last z hc (by rw [mem_antidiagonal.mp hq,e] :
        q.1+q.2+c=(i+1+c)+(i+1+c)) g
  rw [show flow z (i+c) q.1 q.2 [c]=_ from t]

theorem pair_both (z : ℝ) (hc : 0 < c) (d : ready i p) :
    pairCost z i c p = z^2*rate z c := by
  rw [pairCost,← border_sum z hc,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have := mem_antidiagonal.mp hq
  rw [bridge_both z d (by unfold ready;omega)]

theorem pair_one (z : ℝ) (hc : 0 < c) (d : p.1 ≤ i) (f : p.2=i+1+j) :
    pairCost z i c p = z*rim z c j := by
  have e (q : State) (h : q ∈ antidiagonal c) :
      bridge z i c p q * SparseEnds.border z 0 q =
        if q.1=j then z*rim z c j else 0 := by
    have u := mem_antidiagonal.mp h
    have l : SparseEnds.link i c p q ↔ q.1=j := by unfold SparseEnds.link;omega
    have a : ¬ ready i p := by unfold ready;omega
    rw [bridge,ite_eq_right (fun b => a b.1),zero_add,(rim_border z hc h).1]
    by_cases e : q.1=j
    · rw [ite_eq_left (l.mpr e),ite_eq_left e,e]
    rw [ite_eq_right (mt l.mp e),ite_eq_right e,zero_mul]
  rw [pairCost,sum_congr rfl e,← sum_filter]
  by_cases h : j ≤ c
  · have g : {q ∈ antidiagonal c | q.1=j} = {(j,c-j)} := by
      ext ⟨x,y⟩
      simp only [mem_filter,mem_antidiagonal,mem_singleton,Prod.mk.injEq]
      omega
    rw [g,sum_singleton]
  have g : {q ∈ antidiagonal c | q.1=j} = ∅ := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_antidiagonal,notMem_empty,iff_false]
    omega
  rw [g,sum_empty]
  simp [rim,h]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
