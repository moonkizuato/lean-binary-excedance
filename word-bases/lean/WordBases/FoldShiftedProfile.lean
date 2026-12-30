module
public import WordBases.FoldShiftedChoice

/-! The endpoint branch stays fixed. Each power uses the translated argument. A uniform tail estimate makes this maximum finite even after translation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def candidate (x z : ℝ) (r : ℕ) := if 2 ≤ r then term (x+4*z) r else 2+x

def profile (B : ℕ) (x z : ℝ) :=
  (range (B+1)).sup' nonempty_range_add_one (candidate x z)

theorem inside_profile (e : r ≤ B) (x z : ℝ) : candidate x z r ≤ profile B x z :=
  le_sup' (candidate x z) (mem_range.mpr (Nat.lt_succ_of_le e))

theorem base_profile (B : ℕ) (x z : ℝ) : 2+x ≤ profile B x z := by
  simpa [candidate] using inside_profile (Nat.zero_le B) x z

theorem short_power (p : 0 < z) (low : z ≤ 1/32) (h : 0 ≤ x) (e : x ≤ r) :
    term (x+4*z) r ≤ 2 := by
  rcases le_or_gt (x+4*z) (r:ℝ) with l|l
  · exact (tail_le (by positivity) l).trans (by norm_num)
  cases r with
  | zero => rw [term_zero]; norm_num
  | succ k =>
    let y := (x+4*z)/(↑(k+1:ℕ):ℝ)
    have q : (0:ℝ)<↑(k+1:ℕ) := by positivity
    have t : 1 < y := (one_lt_div q).mpr l
    have u : ((k:ℝ)+1)*(y-1) ≤ 4*z := by
      rw [← Nat.cast_succ, mul_sub,mul_one]
      unfold y
      rw [mul_div_cancel₀ _ q.ne']
      linarith only [e]
    have a := power_gap (zero_lt_one.trans t) zero_le_one k u
    rw [one_pow] at a
    have f := mul_le_mul low (pow_le_pow_right₀ t.le (Nat.le_succ k))
      (pow_nonneg (zero_lt_one.trans t).le k) (by norm_num : (0:ℝ) ≤ 1/32)
    change z*y^k ≤ 1/32*y^(k+1) at f
    change y^(k+1) ≤ 2
    linarith only [a,f]

theorem whole_profile (p : 0 < z) (low : z ≤ 1/32) (h : 0 ≤ x)
    (b : x ≤ B) (r : ℕ) : candidate x z r ≤ profile B x z := by
  rcases le_or_gt r B with a|a
  · exact inside_profile a x z
  apply le_trans _ (base_profile B x z)
  unfold candidate
  split
  · have g : (B:ℝ) ≤ r := by exact_mod_cast a.le
    exact (short_power p low h (b.trans g)).trans (by linarith)
  exact le_rfl

theorem profile_attained (B : ℕ) (x z : ℝ) :
    ∃ r : ℕ, 0 < r ∧ profile B x z = candidate x z r := by
  obtain ⟨k,_,e⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n:=B)) (candidate x z)
  rcases k with _|k
  · exact ⟨1,one_pos,by simpa [profile,candidate] using e⟩
  exact ⟨_,Nat.succ_pos k,e⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
