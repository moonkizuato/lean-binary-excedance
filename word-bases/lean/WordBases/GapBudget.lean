module
public import WordBases.NoMotion

/-! A fixed suffix and two unchanged words allow at most two first
gap lengths. If there are two, they are 0 and 1, or 1 and 2. -/
@[expose] public section
namespace WordBases.Window
open SequenceProofs RisingRows

variable {h s r m n i j : ℕ}

def validGaps (h s r m n : ℕ) : Set ℕ :=
  {t | (minor h (stretch s r t) m n)^2 = 1}

private theorem nonconstant (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (hi : i ∈ validGaps h s r m n) :
    minor h (2^s+r) m n ≠ minor h r m n := by
  intro e
  change (minor h (stretch s r i) m n)^2=1 at hi
  rw [minor_stretch bound,e,show (2:ℤ)^i * minor h r m n +
    (1-(2:ℤ)^i)*minor h r m n = minor h r m n by ring] at hi
  exact no_slide_all bound width wr wm wn hi e

private theorem sign {a : ℤ} (u : a^2=1) : a=1 ∨ a= -1 := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u
  tauto

/-- An effective bound in terms of the signed minor with the first one erased. -/
theorem first_gap_bound (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (hi : i ∈ validGaps h s r m n) :
    2^i ≤ (minor h r m n).natAbs + 1 := by
  have ne := nonconstant bound width wr wm wn hi
  let a := minor h (2^s+r) m n
  let b := minor h r m n
  let d := minor h (stretch s r i) m n
  have hd : d = 1 ∨ d= -1 := sign hi
  have dv : (2:ℤ)^i ∣ d-b := by
    refine ⟨a-b,?_⟩
    unfold d a b
    rw [minor_stretch bound]
    ring
  have nz : d ≠ b := by
    intro eq
    have z : (2:ℤ)^i*(a-b)=0 := by
      unfold d at eq
      rw [minor_stretch bound] at eq
      unfold a b at *
      linarith
    exact ne (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity)))
  have p : (2:ℤ)^i ≤ ((minor h r m n).natAbs:ℤ) + 1 := by
    rcases lt_or_gt_of_ne nz with e|e
    · have := Int.le_of_dvd (show 0 < b-d by omega) (by
        rw [← neg_sub]; exact dvd_neg.mpr dv : (2:ℤ)^i ∣ b-d)
      unfold b at *
      omega
    · have := Int.le_of_dvd (show 0 < d-b by omega) dv
      unfold b at *
      omega
  exact_mod_cast p

private theorem short_pair {a b : ℤ} (ne : a ≠ b) (lt : i<j)
    (lo : ((2:ℤ)^i*a+(1-2^i)*b)^2=1)
    (hi : ((2:ℤ)^j*a+(1-2^j)*b)^2=1) :
    (i=0 ∧ j=1 ∨ i=1 ∧ j=2) ∧ (b=3 ∨ b= -3) := by
  have low := sign lo
  have high := sign hi
  have diff : (2:ℤ)^i < 2^j := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)) lt
  have p : (2:ℤ)^j - 2^i ≤ 2 := by
    have h1 : (2:ℤ)^j-2^i > 0 := by omega
    rcases lt_or_gt_of_ne ne with e|e
    · have t := mul_le_mul_of_nonneg_left (show 1≤b-a by omega) h1.le
      rcases low with l|l <;> rcases high with r|r <;> linarith only [t,l,r]
    · have t := mul_le_mul_of_nonneg_left (show 1≤a-b by omega) h1.le
      rcases low with l|l <;> rcases high with r|r <;> linarith only [t,l,r]
  have q := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).monotone
    (show i+1 ≤ j by omega)
  rw [pow_succ] at q
  have j2 : j ≤ 2 := by
    by_contra bad
    have t := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)) (show 2 < j by omega)
    norm_num at t
    omega
  rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at p <;> norm_num at low high ⊢ <;> omega

theorem two_gaps (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (hi : i ∈ validGaps h s r m n) (hj : j ∈ validGaps h s r m n) (lt : i<j) :
    (i=0 ∧ j=1 ∨ i=1 ∧ j=2) ∧ (minor h r m n=3 ∨ minor h r m n= -3) := by
  have ne := nonconstant bound width wr wm wn hi
  apply short_pair ne lt
  · rw [← minor_stretch bound]; exact hi
  · rw [← minor_stretch bound]; exact hj

theorem first_gap_parity (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h) :
    Set.InjOn (fun t => t%2) (validGaps h s r m n) := by
  intro i hi j hj same
  change i%2=j%2 at same
  rcases lt_trichotomy i j with lt|e|gt
  · have := (two_gaps bound width wr wm wn hi hj lt).1; omega
  · exact e
  · have := (two_gaps bound width wr wm wn hj hi gt).1; omega

theorem finite_first_gap_all (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h) :
    (validGaps h s r m n).Finite :=
  Set.Finite.of_injOn (t:={0,1}) (fun i _ => Nat.mod_two_eq_zero_or_one i)
    (first_gap_parity bound width wr wm wn) (by simp)

theorem first_gap_count (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h) :
    (validGaps h s r m n).ncard ≤ 2 := by
  have p := Set.ncard_le_ncard_of_injOn (t:={0,1}) (fun i => i%2)
    (fun i _ => Nat.mod_two_eq_zero_or_one i) (first_gap_parity bound width wr wm wn) (by simp)
  rwa [Set.ncard_pair (by decide : (0:ℕ) ≠ 1)] at p

end WordBases.Window
