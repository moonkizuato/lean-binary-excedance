module
public import WordBases.IntegerLimit

/-! A sharp converse. Exact saturation of the explicit sequence
is already detected by its leading term on the moving cap. -/
@[expose] public section
namespace WordBases.Pieces
variable {r : ℕ}

noncomputable def diagonal (m : ℕ) := (visible m (m+5)).ncard

theorem stable_rate (four : (bases 4).Finite) (tail : Ordinary) :
    AtRate diagonal ((bases 4).ncard+42) ∧
      AtRate (fun m => (allShort m).ncard) ((bases 4).ncard+42) := by
  obtain ⟨M,h⟩ := model_eventual four tail
  constructor
  · intro k
    obtain ⟨N,g⟩ := model_converges (bases 4).ncard k
    refine ⟨M+N+2,fun m hm => ?_⟩
    rw [diagonal,h m (by omega) _ le_rfl (by omega)]
    exact g m (by omega)
  · intro k
    obtain ⟨N,g⟩ := model_converges (bases 4).ncard k
    refine ⟨N+2,fun m hm => ?_⟩
    dsimp only
    rw [(model_total four tail (m:=m) (by omega)).2]
    exact g m (by omega)

theorem rate_iff :
    AtRate diagonal r ↔ (bases 4).Finite ∧ Ordinary ∧ r=(bases 4).ncard+42 := by
  constructor
  · intro rate
    have good : (bases 4).Finite ∧ Ordinary := by
      by_contra fail
      obtain ⟨N,h⟩ := rate 1
      obtain ⟨M,g⟩ := ratio_diverges fail (r+1)
      let m := max N M
      have a := h m (le_max_left _ _)
      have b : (3:ℤ)^m*((r:ℤ)+1)<(diagonal m:ℤ) := by
        exact_mod_cast (g m (le_max_right _ _))
      rw [Nat.cast_one,one_mul] at a
      have c := (abs_le.mp a).2
      linarith [Int.natCast_nonneg (diagonal m)]
    exact ⟨good.1,good.2,rate_unique rate (stable_rate good.1 good.2).1⟩
  · rintro ⟨four,tail,rfl⟩
    exact (stable_rate four tail).1

theorem sharp_limit :
    AtRate diagonal 172 ↔ (bases 4).ncard=130 ∧ Ordinary := by
  rw [rate_iff]
  constructor
  · rintro ⟨_,tail,e⟩
    exact ⟨by omega,tail⟩
  · rintro ⟨e,tail⟩
    exact ⟨Set.finite_of_ncard_ne_zero (by omega),tail,by omega⟩

theorem sharp_everywhere :
    AtRate diagonal 172 ↔ ∀ m≥2, ∀ L≥m+5, Tight m L := by
  rw [sharp_limit]
  constructor
  · rintro ⟨four,tail⟩ m hm L room
    have f := Set.finite_of_ncard_ne_zero (show (bases 4).ncard≠0 by omega)
    have h := model_total f tail hm
    have u : (visible m L).ncard ≤ (allShort m).ncard := by
      rw [visible_upto]
      exact Set.ncard_le_ncard (s:=upto (allShort m) L) (fun _ a => a.1) h.1
    rw [h.2,four,model_zero] at u
    exact le_antisymm u (witness_lower _ hm _ room)
  · intro f
    have h := (all_caps (m:=4) le_rfl).mp (f 4 (by decide))
    have full : ∀ L≥9, (visible 4 L).ncard=130 := h.1
    have e := (remove_cap full).2
    rw [allShort_small le_rfl] at e
    refine ⟨e,?_⟩
    intro j hj L
    have g := (all_caps (m:=j+3) (by omega)).mp (f _ (by omega))
    exact (choices_mono j (le_max_left L (j+8))).trans_eq
      (g.2 j hj le_rfl _ (le_max_right _ _))

end WordBases.Pieces
