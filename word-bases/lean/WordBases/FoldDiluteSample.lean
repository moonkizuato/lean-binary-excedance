module
public import WordBases.FoldDiluteSwitch

/-! Realize a prescribed positive scaled length at every sufficiently large integer length. Interior phases then give exact support counts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

def sample (x : ℝ) (n : ℕ) := root 2 (x/((n:ℝ)-1))

theorem sample_spec (hx : 0 < x) (hn : 2 ≤ n) :
    0 < sample x n ∧ scaled n (sample x n)=x := by
  have p : 0 < (n:ℝ)-1 := by
    have a : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨a,b⟩ := root_spec (by decide : 0 < 2) (show 0 < x/((n:ℝ)-1) by positivity)
  exact ⟨a,by rw [scaled,sample,b,mul_div_cancel₀ _ p.ne']⟩

theorem scaled_mono (hn : 2 ≤ n) (hx : 0 < x) (p : x < y) :
    scaled n x < scaled n y := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ p hx.le (by decide)) (by linarith)

theorem sample_increasing (hx : 0 < x) (e : x < y) (hn : 2 ≤ n) :
    sample x n < sample y n := by
  obtain ⟨_,p⟩ := sample_spec hx hn
  obtain ⟨a,q⟩ := sample_spec (hx.trans e) hn
  by_contra! b
  rcases lt_or_eq_of_le b with f|f
  · have t := scaled_mono hn a f
    linarith only [t,p,q,e]
  rw [f,p] at q
  exact e.ne q

theorem sample_small (hx : 0 < x) (hu : 0 < u) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → sample x n < u := by
  obtain ⟨k,e⟩ := exists_nat_gt (x/u^2)
  refine ⟨k+2,by omega,fun n hn => ?_⟩
  have t : (k:ℝ)+2 ≤ n := by exact_mod_cast hn
  obtain ⟨p,q⟩ := sample_spec hx (by omega : 2 ≤ n)
  have r := (div_lt_iff₀ (by positivity : 0 < u^2)).mp e
  by_contra! f
  have a := pow_le_pow_left₀ hu.le f 2
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)-1 by linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [scaled] at q
  linarith only [b,q,r,mul_le_mul_of_nonneg_right (by linarith only [t] : (k:ℝ) ≤ n-1) (sq_nonneg u)]

theorem realization (hx : 0 < x) (a : Interior x r) :
    ∃ B N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Small B n (sample x n) ∧ Only n (sample x n) r := by
  obtain ⟨δ,p,f⟩ := support_stable hx.le
  obtain ⟨B,hB⟩ := exists_nat_gt (x+2)
  have b := ceiling_pos B
  have c := cost_pos B
  let u := min (min δ 1) (min (1/(4*ceiling B)) (1/(ceiling B*cost B)))
  have up : 0 < u := by unfold u;positivity
  obtain ⟨N,hN,g⟩ := sample_small hx up
  refine ⟨B,N,hN,fun n hn => ?_⟩
  have t := hN.trans hn
  obtain ⟨q,e⟩ := sample_spec hx t
  have h := g n hn
  simp only [u,lt_min_iff] at h
  have reg := near_regime hB q hx.le h.1.2 (by rw [e];simp) h.2.1
  have m := (lt_div_iff₀ (mul_pos b c)).mp h.2.2
  refine ⟨⟨reg,by linarith only [m]⟩,fun ls l j => ?_⟩
  obtain ⟨k,w,v⟩ := f n _ t q h.1.1 (by rw [e];simpa using p) ls l j
  rw [(interior_exact hx.le a k).mp v] at w
  exact w

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
