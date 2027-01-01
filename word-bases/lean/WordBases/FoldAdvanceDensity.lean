module
public import WordBases.FoldAdvancePrediction
public import WordBases.FoldAdvanceSieve

/-! A density-one assertion for a growing number of simultaneous two-point decisions. Both the starting length and the near-square exclusions are counted. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

variable {M : ℕ}

theorem loss_rate (hk : 2 ≤ k) (e : 0 < M) :
    ((#(excluded k M):ℝ)/M)^2 ≤ 36864*((k:ℝ)+2)^7/M := by
  have t : (#(excluded k M):ℝ)^2 ≤ 36864*((k:ℝ)+2)^7*M :=
    by exact_mod_cast excluded_sq hk e
  have p : (0:ℝ) < M := by exact_mod_cast e
  rw [div_pow,div_le_div_iff₀ (by positivity) p]
  exact (mul_le_mul_of_nonneg_right t p.le).trans_eq (by ring)

theorem few_exclusions (hk : 2 ≤ k) (e : 0 < M) (hu : 0 < u)
    (d : 36864*((k:ℝ)+2)^7 < M*u^2) : (#(excluded k M):ℝ)/M < u := by
  have p : (0:ℝ) < M := by exact_mod_cast e
  have t := (loss_rate hk e).trans_lt ((div_lt_iff₀' p).mpr d)
  by_contra! bad
  exact t.not_ge (pow_le_pow_left₀ hu.le bad 2)

theorem density_one {K : ℕ → ℕ} (hk : ∀ M : ℕ, 2 ≤ K M)
    (g : ∀ t : ℝ, 0 < t → ∃ B : ℕ, ∀ M : ℕ, B ≤ M → ((K M:ℝ)+2)^7 < M*t)
    (hu : 0 < u) : ∃ B : ℕ, ∀ M : ℕ, B ≤ M → (#(excluded (K M) M):ℝ)/M < u := by
  obtain ⟨m,h⟩ := g (u^2/36864) (by positivity)
  refine ⟨m+1,fun M e => few_exclusions (hk M) (by omega) hu ?_⟩
  linarith only [h M (by omega)]

theorem density_fixed (hk : 2 ≤ k) (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → (#(excluded k M):ℝ)/M < u := by
  refine density_one (K:=fun _ => k) (fun _ => hk) ?_ hu
  intro t h
  obtain ⟨B,b⟩ := exists_nat_gt (((k:ℝ)+2)^7/t)
  exact ⟨B,fun _ a => (div_lt_iff₀ h).mp (b.trans_le (Nat.cast_le.mpr a))⟩

theorem grid_law (g : 0 < n) (e : n ≤ M) (h : n ∉ excluded k M) (hr : 2 ≤ r) (a : r ≤ k) :
    Segment n k ∧
    (∀ j : ℕ, (threshold n r < mesh n j ∧ mesh n j < sample (junction r) n) ↔
      j=tick n r-1 ∨ j=tick n r) ∧
    ∀ j : ℕ, tick n r-2 ≤ j → j ≤ tick n r+1 →
      ((Predicted n j r ∧ Only n (mesh n j) (r+1)) ↔ j=tick n r-1 ∨ j=tick n r) := by
  obtain ⟨p,q⟩ := outside e g h
  have t := (size_mono a).trans p
  exact ⟨cubic_segment p,two_points hr t (q r hr a),
    fun _ l d => two_disagreements hr t (q r hr a) l d⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
