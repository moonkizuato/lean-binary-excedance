module
public import WordBases.FoldSpaceTransitions

/-! All positive integers occur. Endpoint ties, open phases and the limit at zero are consequences of a common monotonicity criterion. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem cross_nonneg (hk : 0<k) (hb : 1≤B) :
    0 ≤ cross B k ↔ crossing k ≤ B := by
  obtain ⟨p,_,e⟩ := crossing_spec hk
  constructor
  · intro h
    by_contra! bad
    exact ((h.trans_lt (cross_base hk hb bad)).ne e.symm)
  intro h
  rcases lt_or_eq_of_le h with g|g
  · exact e.ge.trans (cross_base hk p.le g).le
  rw [← g,e]

theorem cross_nonpos (hk : 0<k) (hb : 1≤B) :
    cross B k ≤ 0 ↔ B ≤ crossing k := by
  obtain ⟨p,_,e⟩ := crossing_spec hk
  constructor
  · intro h
    by_contra! bad
    exact ((cross_base hk p.le bad).trans_le h).ne e
  intro h
  rcases lt_or_eq_of_le h with g|g
  · exact (cross_base hk hb g).le.trans e.le
  rw [g,e]

theorem base_order {y : ℝ} (hz : 0<z) (hy : 0<y) (hk : 0<k) :
    base z k ≤ base y k ↔ z≤y := by
  constructor
  · intro h
    by_contra! bad
    exact h.not_gt (base_growth hy bad hk)
  intro h
  rcases lt_or_eq_of_le h with g|rfl
  · exact (base_growth hz g hk).le
  exact le_rfl

theorem base_at (hk : 0<k) : base (threshold k) k=crossing k :=
  (threshold_pair hk).1.trans (threshold_rate hk)

theorem base_next (hk : 0<k) : base (threshold k) (k+1)=crossing k :=
  (threshold_pair hk).2.trans (threshold_rate hk)

theorem phase (hz : 0<z) (hk : 0<k) :
    base z k = rho z ↔ threshold k ≤ z ∧ (k=1 ∨ z ≤ threshold (k-1)) := by
  have left := base_order (threshold_spec hk).1 hz hk
  rw [base_at hk] at left
  have right : k≠1 → (base z k ≤ crossing (k-1) ↔ z ≤ threshold (k-1)) := by
    intro ne
    have b := base_next (by omega : 0<k-1)
    rw [Nat.sub_add_cancel hk] at b
    rw [← b,base_order hz (threshold_spec (by omega)).1 hk]
  rw [winner_iff hz hk]
  constructor
  · rintro ⟨p,t⟩
    refine ⟨left.mp ((cross_nonneg hk p.le).mp t.right),?_⟩
    by_cases e : k=1
    · exact Or.inl e
    exact Or.inr ((right e).mp ((cross_nonpos (by omega) p.le).mp (t.left.resolve_left e)))
  rintro ⟨a,b⟩
  have le := left.mpr a
  have p := (crossing_spec hk).1.trans_le le
  refine ⟨p,hk,?_,(cross_nonneg hk p.le).mpr le⟩
  by_cases e : k=1
  · exact Or.inl e
  exact Or.inr ((cross_nonpos (by omega) p.le).mpr ((right e).mpr (b.resolve_left e)))

theorem exactly_two (hk : 0<k) (hj : 0<j) :
    base (threshold k) j=rho (threshold k) ↔ j=k ∨ j=k+1 := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := (phase (threshold_spec hk).1 hj).mp h
    have e : k≤j := le_of_not_gt (fun g => a.not_gt (threshold_order hj g))
    rcases b with f|f
    · omega
    by_contra! bad
    exact f.not_gt (threshold_order hk (by omega : k<j-1))
  rintro (rfl|rfl)
  · exact (threshold_pair hj).1
  exact (threshold_pair hk).2

theorem threshold_limit :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → 0<threshold n ∧ threshold n<ε := by
  intro ε h
  obtain ⟨k,hk,g⟩ := (spacing_formula h).2
  have l := ((phase h hk).mp g).1
  exact ⟨k+1,fun n hn => ⟨(threshold_spec (by omega)).1,
    (threshold_order hk (show k<n by omega)).trans_le l⟩⟩

theorem first_value :
    threshold 1 = root 2 ((root 3 2)^2/(root 3 2 + 2)) := by
  obtain ⟨p,_,e⟩ := crossing_spec (by decide : 0<1)
  rw [cross_one,sub_eq_zero] at e
  obtain ⟨u,r⟩ := root_spec (by decide : 0<3) (by norm_num : (0:ℝ)<2)
  have eq : crossing 1=root 3 2 := by
    apply le_antisymm
    · rw [← pow_le_pow_iff_left₀ (zero_le_one.trans p.le) u.le (by decide : 3≠0),e,r]
    rw [← pow_le_pow_iff_left₀ u.le (zero_le_one.trans p.le) (by decide : 3≠0),e,r]
  simp only [threshold,eq,Nat.cast_one,pow_one,one_mul]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
