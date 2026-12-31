module
public import WordBases.FoldFrequencyMarked

/-! Filtering a disjoint union of progressions conditions the distribution on an early change. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def markedCount (x : ℝ) (n : ℕ) := ((lengths n).filter (below x)).card
def picked (x : ℝ) (d j : ℕ) := number (fun i => below x (point d i)) 0 j

theorem index_set (n d : ℕ) :
    portion n d=(Ioc 0 (tail n d)).image (point d) := by
  ext m
  rw [portion,mem_image,mem_image]
  unfold point tail
  constructor
  · rintro ⟨j,a,rfl⟩
    obtain ⟨b,c⟩ := mem_Ioc.mp a
    exact ⟨j-left d,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  rintro ⟨j,a,rfl⟩
  obtain ⟨b,c⟩ := mem_Ioc.mp a
  exact ⟨left d+j,mem_Ioc.mpr ⟨by omega,by omega⟩,rfl⟩

theorem portion_pick (n d : ℕ) (x : ℝ) :
    ((portion n d).filter (below x)).card=picked x d (tail n d) := by
  rw [index_set,filter_image,card_image_of_injective]
  · rfl
  intro i j h
  unfold point at h
  omega

theorem split_marked (h : startN ≤ n) (x : ℝ) :
    markedCount x n =
    (∑ d ∈ Ioc 20001 (nominalWidth n), picked x d (size d))+
      picked x (nominalWidth n+1) (tail n (nominalWidth n+1)) := by
  have p := (disjoint n (nominalWidth n+1)).mono
    (g := fun i => (portion n i).filter (below x))
    (fun i => filter_subset _ _)
  rw [markedCount,union h,filter_biUnion,card_biUnion p,sum_Ioc_succ_top (width_min h)]
  refine congrArg₂ Nat.add ?_ (portion_pick _ _ _)
  apply sum_congr rfl
  intro d t
  obtain ⟨l,r⟩ := mem_Ioc.mp t
  exact (portion_pick n d x).trans (congrArg (picked x d) (tail_full h l r))

theorem full_error (p : 20002 ≤ d) (l : 0 ≤ x) (r : x ≤ 1) :
    |(picked x d (size d):ℝ)-x*size d| ≤ 15 := by
  have t := mark_error (show 20001 ≤ d-1 by omega) l r
  rw [show d-1+1=d by omega,error,Nat.sub_zero] at t
  exact t

theorem sum_error (k : ℕ) (l : 0 ≤ x) (r : x ≤ 1) :
    |((∑ d ∈ Ioc 20001 k, picked x d (size d):ℕ):ℝ)-x*total k| ≤ 15*k := by
  unfold total
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ Ioc 20001 k, (15:ℝ) := sum_le_sum fun d t => full_error (mem_Ioc.mp t).1 l r
    _ ≤ 15*(k:ℝ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le k _)) (by norm_num)

theorem marked_error (h : startN ≤ n) (l : 0 ≤ x) (r : x ≤ 1) :
    |(markedCount x n:ℝ)-x*count n| ≤ 16*((nominalWidth n+1:ℕ):ℝ) := by
  have t := width_min h
  have p : 20002 ≤ nominalWidth n+1 := by omega
  let d := nominalWidth n+1
  have k : tail n d ≤ d := by
    apply le_trans _ (size_bounds p).2.2.2
    exact Nat.sub_le_sub_right (min_le_left _ _) _
  have u := trivial_error l r (fun i => below x (point d i)) 0 (tail n d)
  rw [error,Nat.sub_zero] at u
  have z : |(picked x d (tail n d):ℝ)-x*tail n d| ≤ (d:ℝ) :=
    u.trans (Nat.cast_le.mpr k)
  rw [split_marked h,count_total h,Nat.cast_add,Nat.cast_add,mul_add,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (sum_error _ l r) z).trans
  unfold d
  push_cast
  linarith only

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
