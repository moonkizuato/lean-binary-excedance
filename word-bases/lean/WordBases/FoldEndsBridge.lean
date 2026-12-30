module
public import WordBases.FoldEndsBorder

/-! A symmetric expression for the middle digit of a vector with three occupied sites. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

abbrev link (i j : ℕ) (p r : State) :=
  (p.1+r.1=i+1+j ∧ p.2 ≤ i ∧ r.2 ≤ j) ∨
  (p.2+r.2=i+1+j ∧ p.1 ≤ i ∧ r.1 ≤ j)

def bridge (z : ℝ) (i j : ℕ) (p r : State) :=
  (if ready i p ∧ ready j r then z^2 else 0)+(if link i j p r then z else 0)

def back (n : ℕ) (q : State) : State := (n-q.1,n-q.2)

theorem link_flip {p r : State} (e : link i j p r) : link j i r p := by
  unfold link at *
  omega

theorem link_toggle {p r : State} (e : link i j p r) : ready i p ↔ ¬ready j r := by
  unfold link at e
  unfold ready
  omega

theorem bridge_nn (hz : 0 < z) (i j : ℕ) (p r : State) :
    0 ≤ bridge z i j p r := by
  unfold bridge
  split_ifs <;> positivity

theorem bridge_both (z : ℝ) {p r : State} (h : ready i p) (g : ready j r) :
    bridge z i j p r=z^2 := by
  rw [bridge,ite_eq_left ⟨h,g⟩,ite_eq_right (fun l => (link_toggle l).mp h g),add_zero]

theorem bridge_move (z : ℝ) {q : State} (p : State) (e : i+1+j=n) (h : ready n q) :
    move z i p q = bridge z i j p (back n q) := by
  unfold ready at h
  have f : past i q ↔ ready j (back n q) := by
    simp only [past,ready,back]
    omega
  have g : edge i p q ↔ link i j p (back n q) := by
    simp only [edge,link,back]
    omega
  simp only [move,bridge,f,g]

theorem back_move (z : ℝ) {q : State} (e : i+1+j=n) (h : ready n q) :
    move z i q (n,n) = border z j (back n q) := by
  unfold ready at h
  have f : ready i q ↔ past j (back n q) := by
    simp only [past,ready,back]
    omega
  have g : edge i q (n,n) ↔ edge j (0,0) (back n q) := by
    simp only [edge,back]
    omega
  have a : past i (n,n) := ⟨by simp;omega,by simp;omega⟩
  have b : ready j (0,0) := ⟨by simp,by simp⟩
  have f' : ready i q ∧ past i (n,n) ↔ ready j (0,0) ∧ past j (back n q) :=
    (and_iff_left a).trans (f.trans (and_iff_right b).symm)
  simp only [border,move,f',g]


theorem back_sum (z : ℝ) (p : State) (g : i+1+j=n) (h : d+1+k=n)
    (e : s+b=n+n) :
    (∑ q ∈ antidiagonal s, move z i p q * move z d q (n,n)) =
    ∑ r ∈ antidiagonal b, bridge z i j p r * border z k r := by
  calc
    _ = ∑ q ∈ antidiagonal s with ready n q, move z i p q * move z d q (n,n) := by
      symm
      refine sum_subset (filter_subset _ _) (fun q hq ne => ?_)
      have bad : ¬ready n q := fun r => ne (mem_filter.mpr ⟨hq,r⟩)
      unfold ready at bad
      rw [move_vanish z d q (n,n) (by dsimp;omega),mul_zero]
    _ = ∑ r ∈ antidiagonal b with ready n r, bridge z i j p r * border z k r := by
      refine sum_bij' (fun q _ => back n q) (fun r _ => back n r) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        simp only [mem_filter,mem_antidiagonal,ready,back] at hq ⊢
        omega
      · intro q hq
        simp only [mem_filter,mem_antidiagonal,ready,back] at hq ⊢
        omega
      · intro q hq
        have r := (mem_filter.mp hq).2
        unfold ready at r
        exact Prod.ext (by dsimp [back];omega) (by dsimp [back];omega)
      · intro q hq
        have r := (mem_filter.mp hq).2
        unfold ready at r
        exact Prod.ext (by dsimp [back];omega) (by dsimp [back];omega)
      · intro q hq
        have r := (mem_filter.mp hq).2
        rw [bridge_move z p g r,back_move z h r]
    _ = _ := by
      refine sum_subset (filter_subset _ _) (fun r hr ne => ?_)
      have bad : ¬ready n r := fun t => ne (mem_filter.mpr ⟨hr,t⟩)
      unfold ready at bad
      have u : ¬ready j r := by unfold ready;omega
      have f : ¬link i j p r := by unfold link;omega
      rw [bridge,ite_eq_right (fun e => u e.2),ite_eq_right f,zero_add,zero_mul]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
