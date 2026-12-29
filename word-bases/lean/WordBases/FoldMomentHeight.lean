module
public import WordBases.FoldMomentRecurrence
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! Selecting k cells anywhere in the pair has a unique maximizing target at every feasible order. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def pick (k : ℕ) (v : List ℕ) :=
  ∑ p ∈ fiber v, (p.1.length+p.2.length).choose k

def best (k n : ℕ) := ∑ z ∈ antidiagonal k, n.choose z.1 * coeff z.2 n

theorem pick_expand (k v) :
    pick k v = ∑ z ∈ antidiagonal k, (occupied v).choose z.1 * count z.2 0 0 0 v := by
  simp only [count,mul_sum]
  rw [sum_comm,pick,fiber,sum_image (mat_inj _)]
  refine sum_congr rfl ?_
  rintro ⟨u,t⟩ h
  simp only [materialize,height_add h,Nat.add_choose_eq]

theorem pick_value (k n) : pick k (List.replicate n 2)=best k n := by
  rw [pick_expand,full,best]
  simp only [value]

theorem pick_le (k v) : pick k v ≤ best k v.length := by
  rw [pick_expand,best]
  exact sum_le_sum (fun _ _ => Nat.mul_le_mul (Nat.choose_le_choose _ (occupied_le v)) (le ..))

theorem pick_strict {v : List ℕ} (h : k≤2*v.length) (e : v≠List.replicate v.length 2) :
    pick k v < best k v.length := by
  rw [pick_expand,best]
  apply sum_lt_sum (fun _ _ => Nat.mul_le_mul (Nat.choose_le_choose _ (occupied_le v)) (le ..))
  let j := if k≤v.length then 0 else v.length
  have lo : j≤v.length := by unfold j;split <;> omega
  have u : v.length≠2 ∨ j≠1 := by unfold j;split <;> omega
  have l : j≤k := by unfold j;split <;> omega
  have r : k-j≤v.length := by unfold j;split <;> omega
  have s := lt_of_le_of_ne (le j 0 0 0 v) (fun t => e (unique v lo u t))
  refine ⟨(k-j,j),mem_antidiagonal.mpr (Nat.sub_add_cancel l),?_⟩
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose (k-j) (occupied_le v)))
    (Nat.mul_lt_mul_of_pos_left s (Nat.choose_pos r))

theorem pick_maximum (v : List ℕ) (h : k≤2*v.length) :
    pick k v ≤ best k v.length ∧
    (pick k v=best k v.length ↔ v=List.replicate v.length 2) := by
  refine ⟨pick_le ..,?_,fun e => (congrArg (pick k) e).trans (pick_value ..)⟩
  intro hit
  by_contra ne
  exact (pick_strict h ne).ne hit

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
