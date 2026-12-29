module
public import WordBases.FoldSpaceUpper

/-! The binomial-moment comparison transfers to any linearly ordered field for weights at least one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z : K} {i n : ℕ}

open Moment

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem binomial (z : K) (h : i≤n) :
    z^i=∑ j ∈ range (n+1), (z-1)^j * (i.choose j : K) := by
  calc
    _ = ∑ j ∈ range (i+1), (z-1)^j * (i.choose j : K) := by
      simpa using add_pow (z-1) 1 i
    _ = _ := by
      refine sum_subset (range_mono (by omega)) (fun j _ ne => ?_)
      rw [mem_range] at ne
      rw [Nat.choose_eq_zero_of_lt (by omega : i<j),Nat.cast_zero,mul_zero]

theorem cells_le {v : List ℕ} {p : Tiles × Tiles} (h : p ∈ fiber v) :
    p.1.length+p.2.length ≤ 2*v.length := by
  obtain ⟨⟨u,t⟩,hc,rfl⟩ := mem_image.mp h
  obtain ⟨hu,ht,_⟩ := (mem_choices ..).mp hc
  simp only [materialize,tile_length]
  have := occupied_le u
  have := occupied_le t
  omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expansion (z : K) (v : List ℕ) :
    Spacing.mass z v = ∑ j ∈ range (2*v.length+1), (z-1)^j*(pick j v : K) := by
  simp only [Spacing.mass,pick,Nat.cast_sum,mul_sum]
  rw [sum_comm (s:=range (2*v.length+1))]
  exact sum_congr rfl (fun p hp => binomial z (cells_le hp))

theorem maximum_high (h : 1≤z) (v : List ℕ) :
    Spacing.mass z v ≤ Spacing.mass z (List.replicate v.length 2) := by
  rw [expansion,expansion,List.length_replicate]
  refine sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr h) _))
  rw [pick_value]
  exact Nat.cast_le.mpr (pick_le ..)

theorem unique_high (h : 1≤z) (v : List ℕ) :
    Spacing.mass z v = Spacing.mass z (List.replicate v.length 2) ↔
    v=List.replicate v.length 2 := by
  refine ⟨?_, fun e => congrArg (Spacing.mass z) e⟩
  intro eq
  by_contra bad
  refine (ne_of_lt ?_) eq
  rw [expansion,expansion,List.length_replicate]
  apply sum_lt_sum
  · intro j _
    rw [pick_value]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pick_le ..))
      (pow_nonneg (sub_nonneg.mpr h) _)
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  rw [pick_value,pow_zero,one_mul,one_mul]
  exact Nat.cast_lt.mpr (pick_strict (by omega) bad)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
