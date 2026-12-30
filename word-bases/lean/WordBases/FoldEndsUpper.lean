module
public import WordBases.FoldEndsStrict

/-! A global bound at small weight, and a bound for any vector with at most two occupied sites. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem initial (hz : 0 < z) (hn : 2 ≤ n) (ha : 0 < a)
    (h : a+v.sum=2*n) (g : i+1+v.length=n)
    (l : Light z n ∨ occupied v ≤ 1) :
    flow z i 0 0 (a::v) ≤ z^2*side z n ∧
    (flow z i 0 0 (a::v)=z^2*side z n → a=n ∧ Single n v) := by
  by_cases b : v.sum=0
  · rw [zero_tail b,one_site z (by omega : a=2*n) g]
    have u := one_lt hz hn
    exact ⟨u.le,fun he => (u.ne he).elim⟩
  have t := suffix hz ha (by omega : 0 < v.sum) (l.imp_left (fun p => p.room h))
    (show a+v.sum=n+n by omega) g
  exact lead hz ha hn h t.1 t.2

theorem upper (hz : 0 < z) (hn : 2 ≤ n) (g : v.length=n)
    (l : Light z n ∨ occupied v ≤ 2) :
    mass z v ≤ z^2*side z n ∧ (mass z v = z^2*side z n → v=ends n) := by
  by_cases b : v.sum=2*v.length
  · obtain ⟨i,a,u,ha,rfl⟩ := tail_pos v (by omega)
    rw [g] at b
    simp only [List.length_append,List.length_replicate,List.length_cons] at g
    simp only [List.sum_append,List.sum_replicate,smul_zero,zero_add,List.sum_cons] at b
    rw [count_skip,occupied,ite_eq_right ha.ne'] at l
    have p := initial hz hn ha b (show i+1+u.length=n by omega) (l.imp_right (by omega))
    rw [mass_flow,zeros,zero_add]
    refine ⟨p.1,fun h => ?_⟩
    obtain ⟨rfl,⟨j,k,rfl⟩⟩ := p.2 h
    simp only [List.length_append,List.length_replicate,List.length_cons] at g
    apply pair_exact hz (by omega : i+j+k+2=a)
    rw [mass_flow,pair,zeros,zero_add]
    exact h
  rw [mass_invalid z v b]
  have q : 0 < z^2*side z n := lt_trans (pow_pos hz 2) (one_lt hz hn)
  exact ⟨q.le,fun h => (q.ne h).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
