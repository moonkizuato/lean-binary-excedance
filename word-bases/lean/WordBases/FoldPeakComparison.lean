module
public import WordBases.FoldPeakThreePeak

/-! The all-twos recurrence is comparable with its own characteristic power at every length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem base_one (hz : 0 < z) : 0 < base z 1 ∧
    (base z 1)^2=z^2*base z 1+2*z^2 := by
  obtain ⟨p,q⟩ := base_spec hz (show 0 < 1 by decide)
  exact ⟨p,by simpa using (score_zero z p 1).mp q⟩

theorem companion (hz : 0 < z) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, A z n ≤ base z 1 ^ n ∧ base z 1 ^ n ≤ M*A z n := by
  obtain ⟨p,q⟩ := base_one hz
  let B := base z 1
  change 0 < B at p
  change B^2=z^2*B+2*z^2 at q
  have r : z^2 < B := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith [pow_pos hz 2]
  let M := B/z^2
  have pos : 0 < M := div_pos p (pow_pos hz 2)
  have one : 1 ≤ M := by
    rw [show M=B/z^2 by rfl,le_div_iff₀ (pow_pos hz 2),one_mul]
    exact r.le
  refine ⟨M,pos,fun n => ?_⟩
  change A z n ≤ B^n ∧ B^n ≤ M*A z n
  induction n using Nat.twoStepInduction with
  | zero => simpa [A] using one
  | one =>
    rw [pow_one,A]
    exact ⟨r.le, (div_mul_cancel₀ B (pow_pos hz 2).ne').ge⟩
  | more n h j =>
    have f : B^(n+2)=z^2*(B^(n+1)+2*B^n) := by
      rw [pow_add B n 2,q,pow_succ]
      ring
    rw [f,A]
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith [h.1,j.1]) (sq_nonneg z)
    rw [← mul_assoc M,mul_comm M (z^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h.2,j.2]) (sq_nonneg z)

theorem eventually_loses (hz : 0 < z) (l : z < threshold 1) (M : ℝ) (hm : 0 < M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M*A z n < peak z n := by
  have r := (spacing_formula hz).1 1 (by decide)
  have g := r.lt_of_ne (fun e => l.not_ge (((phase hz (by decide : 0 < 1)).mp e).1))
  obtain ⟨c,cp,q⟩ := two_sided hz
  obtain ⟨_,_,u⟩ := companion hz
  have p := (base_one hz).1
  have d : 1 < rho z/base z 1 := (lt_div_iff₀ p).mpr (by rwa [one_mul])
  obtain ⟨N,f⟩ := unbounded exists_nat_gt d (M/c)
  refine ⟨N,fun n e => ?_⟩
  have a := f.trans_le (pow_le_pow_right₀ d.le e)
  rw [div_pow,div_lt_div_iff₀ cp (pow_pos p _),mul_comm (rho z ^ n)] at a
  exact (mul_le_mul_of_nonneg_left (u n).1 hm.le).trans_lt (a.trans_le (q n).1)

theorem bounded_loss (hz : 0 < z) :
    (∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, peak z n ≤ M*A z n) ↔ threshold 1 ≤ z := by
  constructor
  · rintro ⟨M,hm,q⟩
    by_contra! bad
    obtain ⟨N,f⟩ := eventually_loses hz bad M hm
    exact (q N).not_gt (f _ le_rfl)
  intro h
  obtain ⟨M,hm,q⟩ := companion hz
  obtain ⟨_,_,g⟩ := two_sided hz
  have e := (phase hz (by decide : 0 < 1)).mpr ⟨h,Or.inl rfl⟩
  refine ⟨M,hm,fun n => (g n).2.trans ?_⟩
  rw [← e]
  exact (q n).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
