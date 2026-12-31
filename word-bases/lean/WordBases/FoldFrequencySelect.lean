module
public import WordBases.FoldFrequencyLocate

/-! Inversion of the counting function, valid at every positive rank. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def nth (r : ℕ) := point (label r) (r-priorCount (label r-1))

theorem point_rank (p : 20001 ≤ k) (a : 1 ≤ j) (b : j ≤ size (k+1)) :
    startN ≤ point (k+1) j ∧ (early (point (k+1) j)).ncard=1 ∧
    count (point (k+1) j)=total k+j := by
  obtain ⟨h,e,w,t⟩ := point_spec p a b
  refine ⟨h,(block_rule h).mpr ⟨_,w⟩,?_⟩
  have f := count_formula h e
  have s := total_formula p
  unfold extra at t
  omega

theorem nth_spec (p : 0 < r) :
    startN ≤ nth r ∧ (early (nth r)).ncard=1 ∧ count (nth r)=r := by
  obtain ⟨f,l,u⟩ := label_spec p
  have h : 20001 ≤ label r-1 := by omega
  have g : label r-1+1=label r := by omega
  have t : total (label r-1+1)=total (label r-1)+size (label r-1+1) :=
    sum_Ioc_succ_top h _
  rw [g] at t
  have b : r-total (label r-1) ≤ size (label r-1+1) := by rw [g];omega
  have q := point_rank h (show 1 ≤ r-total (label r-1) by omega) b
  rw [g,Nat.add_sub_of_le l.le] at q
  rw [nth,priorCount_eq h]
  exact q

theorem mono_count (p : m ≤ n) : count m ≤ count n := by
  apply card_le_card
  intro i h
  obtain ⟨a,b,c⟩ := mem_lengths.mp h
  exact mem_lengths.mpr ⟨a,b.trans p,c⟩

theorem strict_count (h : startN ≤ n) (q : (early n).ncard=1) (p : m < n) :
    count m < count n := by
  apply card_lt_card
  constructor
  · intro i t
    obtain ⟨a,b,c⟩ := mem_lengths.mp t
    exact mem_lengths.mpr ⟨a,b.trans p.le,c⟩
  intro b
  have t := b (mem_lengths.mpr ⟨h,le_rfl,(block_rule h).mp q⟩)
  exact p.not_ge (mem_lengths.mp t).2.1

theorem nth_le (p : 0 < r) : nth r ≤ n ↔ r ≤ count n := by
  obtain ⟨h,q,t⟩ := nth_spec p
  constructor
  · intro a
    exact t ▸ mono_count a
  intro a
  by_contra! z
  have := strict_count h q z
  omega

theorem inverse (h : startN ≤ n) (q : (early n).ncard=1) :
    0 < evaluate n ∧ nth (evaluate n)=n := by
  rw [evaluate_eq]
  have t := strict_count h q (show 0 < n by have := large h;omega)
  have p : 0 < count n := by omega
  have a := (nth_le p).mpr (le_refl (count n))
  refine ⟨p,a.antisymm ?_⟩
  by_contra! z
  have := strict_count h q z
  have := (nth_spec p).2.2
  omega

theorem nth_characterization (p : 0 < r) :
    nth r=n ↔ startN ≤ n ∧ (early n).ncard=1 ∧ evaluate n=r := by
  constructor
  · rintro rfl
    rw [evaluate_eq]
    exact nth_spec p
  rintro ⟨h,q,rfl⟩
  exact (inverse h q).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
