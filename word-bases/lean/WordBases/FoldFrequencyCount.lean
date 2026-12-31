module
public import WordBases.FoldFrequencyBlocks

/-! Counting the early changes by disjoint progressions with one truncated tail. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def lengths (n : ℕ) : Finset ℕ :=
  (Icc startN n).filter fun m => (early m).ncard=1

def count (n : ℕ) := (lengths n).card

def portion (n d : ℕ) : Finset ℕ :=
  (Ioc (left d) (min (right d) ((n-d)/3))).image fun j => d+3*j

def size (d : ℕ) := right d-left d
def tail (n d : ℕ) := min (right d) ((n-d)/3)-left d
def total (k : ℕ) := ∑ d ∈ Ioc 20001 k, size d

theorem mem_lengths : m ∈ lengths n ↔ startN ≤ m ∧ m ≤ n ∧ ∃ d, Block d m := by
  rw [lengths,mem_filter,mem_Icc]
  exact ⟨fun a => ⟨a.1.1,a.1.2,(block_rule a.1.1).mp a.2⟩,
    fun a => ⟨⟨a.1,a.2.1⟩,(block_rule a.1).mpr a.2.2⟩⟩

theorem mem_portion (p : 20002 ≤ d) : m ∈ portion n d ↔ Block d m ∧ m ≤ n := by
  rw [portion,mem_image,block_param p]
  constructor
  · rintro ⟨j,h,rfl⟩
    obtain ⟨a,t⟩ := mem_Ioc.mp h
    rw [le_min_iff] at t
    exact ⟨⟨j,a,t.1,rfl⟩,by omega⟩
  rintro ⟨⟨j,a,t,rfl⟩,r⟩
  exact ⟨j,mem_Ioc.mpr ⟨a,le_min t (by omega)⟩,rfl⟩

theorem card_portion (n d : ℕ) : (portion n d).card=tail n d := by
  unfold portion tail
  rw [card_image_of_injective,Nat.card_Ioc]
  intro a b h
  dsimp at h
  omega

theorem union (h : startN ≤ n) :
    lengths n=(Ioc 20001 (nominalWidth n+1)).biUnion (portion n) := by
  ext m
  rw [mem_lengths,mem_biUnion]
  constructor
  · rintro ⟨t,q,d,p⟩
    have a := min_label t p
    exact ⟨d,mem_Ioc.mpr ⟨a,below_next h p q a⟩,(mem_portion a).mpr ⟨p,q⟩⟩
  rintro ⟨d,t,b⟩
  have a := (mem_Ioc.mp t).1
  obtain ⟨p,q⟩ := (mem_portion a).mp b
  exact ⟨min_length a p,q,d,p⟩

theorem disjoint (n k : ℕ) :
    (↑(Ioc 20001 k) : Set ℕ).PairwiseDisjoint (portion n) := by
  rw [pairwiseDisjoint_iff]
  rintro i p j q ⟨m,e⟩
  have u := (mem_Ioc.mp p).1
  have a := ((mem_portion u).mp (mem_inter.mp e).1).1
  have b := ((mem_portion (mem_Ioc.mp q).1).mp (mem_inter.mp e).2).1
  exact block_unique (min_length u a) a b

theorem tail_full (h : startN ≤ n) (p : 20002 ≤ d) (q : d ≤ nominalWidth n) :
    tail n d=size d := by
  have t := complete h (full_bounds p).2.1 q
  unfold last at t
  unfold tail size
  rw [min_eq_left (by omega)]

theorem count_total (h : startN ≤ n) :
    count n=total (nominalWidth n)+tail n (nominalWidth n+1) := by
  unfold count total
  rw [union h,card_biUnion (disjoint n _),sum_Ioc_succ_top (width_min h),card_portion]
  refine congrArg (·+tail n (nominalWidth n+1)) ?_
  apply sum_congr rfl
  intro i hi
  obtain ⟨p,q⟩ := mem_Ioc.mp hi
  exact (card_portion n i).trans (tail_full h p q)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
