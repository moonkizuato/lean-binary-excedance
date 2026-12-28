module
public import WordBases.LimitAlgebra

/-! The limiting law at each of the seven possible boundary lengths
is equivalent to global saturation at the corresponding leading term. -/
@[expose] public section
namespace WordBases.Pieces
variable {n i r : ℕ}

theorem slice_lower (size : 4≤n) (hi : i≤8) : diagonal n ≤ slice i n := by
  have grow (k : ℕ) (h : k≤7) : diagonal n ≤ slice k n :=
    (visible_mono n (show n+5≤n+7 by omega)).trans
      (visible_extend size (by omega) (by omega))
  by_cases t : i≤7
  · exact grow i t
  have e : i=8 := by omega
  rw [e,slice,shortest (n+3)]
  exact grow 7 le_rfl

theorem slice_limit (four : (bases 4).Finite) (tail : Ordinary) (hi : i≤8) :
    AtRate (slice i) (boundary i 1 3 9*((bases 4).ncard+42)) := by
  obtain ⟨N,h⟩ := upto_eventually four
  apply (boundary_rate (model_converges (bases 4).ncard) i).eventually_eq (N+2)
  intro n hn
  have t := boundary_model (n:=n) (by omega) (tail (n+4) (by omega) (2*n+10)) hi
  dsimp only at t
  rw [four_upto,h _ (by omega)] at t
  exact t

theorem slice_iff (hi : i≤8) :
    AtRate (slice i) r ↔ (bases 4).Finite ∧ Ordinary ∧
      r=boundary i 1 3 9*((bases 4).ncard+42) := by
  constructor
  · intro rate
    have good : (bases 4).Finite ∧ Ordinary := by
      by_contra fail
      obtain ⟨N,h⟩ := rate 1
      obtain ⟨M,g⟩ := ratio_diverges fail (r+1)
      let n := N+M+4
      have a := h n (by unfold n;omega)
      have b : (3:ℤ)^n*((r:ℤ)+1)<(slice i n:ℤ) := by
        exact_mod_cast ((g n (by unfold n;omega)).trans_le
          (slice_lower (n:=n) (by unfold n;omega) hi))
      rw [Nat.cast_one,one_mul] at a
      have c := (abs_le.mp a).2
      linarith [Int.natCast_nonneg (slice i n)]
    exact ⟨good.1,good.2,rate_unique rate (slice_limit good.1 good.2 hi)⟩
  · rintro ⟨four,tail,rfl⟩
    exact slice_limit four tail hi

theorem slice_sharp (hi : i≤8) :
    AtRate (slice i) (boundary i 1 3 9*172) ↔ ∀ m≥2, ∀ L≥m+5, Tight m L := by
  rw [← sharp_everywhere,slice_iff hi,rate_iff]
  have p : 0<boundary i 1 3 9 := by interval_cases i <;> decide
  rw [mul_right_inj' (ne_of_gt p)]

theorem boundary_numbers :
    List.map (fun i => boundary i 1 3 9) (List.range 9) =
      [1,3,9,26,77,220,583,1265,1265] := by decide +kernel

end WordBases.Pieces
