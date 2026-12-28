module
public import WordBases.SpareDifferences

/-! Complementary matrix for any degree. An arbitrary integer vector
on the omitted difference orders must be obtainable from the holes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Polynomial
variable {M D i j p q a b : ℕ} {H : Finset ℕ}

def visible (M : ℕ) (H : Finset ℕ) : Finset ℤ :=
  (range (M+1) \ H).image (fun t : ℕ => (t:ℤ))

def repair (H : Finset ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ t ∈ H, signed i t * x t

theorem mem_visible (ht : i ≤ M) (h : i ∉ H) : (i:ℤ) ∈ visible M H :=
  mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),h⟩,rfl⟩

theorem delta_sub (f w : ℕ → ℤ) (eq : ∀ t, t≤M → t ∉ H → f t=w t) (hi : i≤M) :
    delta f i-delta w i=repair H (fun t => f t-w t) i := by
  let z := fun t => signed i t * (f t-w t)
  unfold delta
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  change ∑ t ∈ range (i+1), z t = ∑ t ∈ H, z t
  refine Eq.trans (b:=∑ t ∈ range (i+1) ∩ H, z t) ?_ ?_
  · symm
    apply sum_subset inter_subset_left
    intro t ht n
    have a : t ∉ H := fun b => n (mem_inter.mpr ⟨ht,b⟩)
    rw [mem_range] at ht
    simp [z,eq t (by omega) a]
  · apply sum_subset inter_subset_right
    intro t ht n
    have a : t ∉ range (i+1) := fun b => n (mem_inter.mpr ⟨b,ht⟩)
    rw [mem_range] at a
    simp [z,signed,Nat.choose_eq_zero_of_lt (show i<t by omega)]

theorem system_iff (M D : ℕ) (H : Finset ℕ) :
    Interpolates (visible M H) D ↔
      ∀ g : ℕ → ℤ, ∃ x : ℕ → ℤ, ∀ i, D < i → i≤M → repair H x i=g i := by
  constructor
  · intro ok g
    obtain ⟨f,hf⟩ := delta_right g
    obtain ⟨P,deg,iv,ev⟩ := ok (fun z => f z.toNat)
    choose w hw using fun t : ℕ => iv (t:ℤ)
    simp only [Int.cast_natCast] at hw
    have eq (t) (ht : t≤M) (a : t ∉ H) : f t=w t := by
      have e := ev t (mem_visible ht a)
      simp only [Int.cast_natCast,Int.toNat_natCast,hw] at e
      exact_mod_cast e.symm
    refine ⟨fun t => f t-w t,fun i lo hi => ?_⟩
    rw [← delta_sub f w eq hi,hf,delta_zero deg w (fun t _ => hw t) lo hi,sub_zero]
  intro ok v
  let f := fun t : ℕ => v t
  obtain ⟨x,hx⟩ := ok (delta f)
  let w := fun t => if t ∈ H then f t-x t else f t
  have eq (t) (_ : t≤M) (a : t ∉ H) : f t=w t := by simp [w,a]
  have zero (i) (lo : D < i) (hi : i≤M) : delta w i=0 := by
    have same : repair H (fun t => f t-w t) i=repair H x i := by
      apply sum_congr rfl
      intro t ht
      simp [w,ht]
    have h := delta_sub f w eq hi
    rw [same,hx i lo hi] at h
    omega
  obtain ⟨P,deg,iv,ev⟩ := delta_fill w zero
  refine ⟨P,deg,iv,?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  have le := Nat.le_of_lt_succ (mem_range.mp a)
  rw [Int.cast_natCast,ev _ le,← eq t le b]

end WordBases.Pieces.WindowPoly.Spare
