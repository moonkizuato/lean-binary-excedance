module
public import WordBases.AreaStep

/-! A pair comes from a suffix and the same suffix prefixed by one.
The light row has zero leading entry. Both rows use ordinary signs. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

def Refused (x : Row) : Prop :=
  ∃ d : ℤ, 2 < d ∧ x.1=0 ∧ d ∣ 2*x.2.1 ∧ d ∣ 2*x.2.2

inductive Orbit : Row → Row → Prop
  | empty : Orbit (0,1,0) (1,0,0)
  | first : Orbit (0,2,1) (3,3,1)
  | again : Orbit (0,4,3) (9,15,7)
  | growing {x y : Row} (h : Ready x y) (e : 0 < excess x y) : Orbit x y
  | rejected {x y : Row} (h : Refused x) : Orbit x y

variable {x y : Row} {k : ℕ}

theorem Refused.step (r : Refused x) (k : ℕ) : Refused (gap k x) := by
  obtain ⟨d,p,h,a,b⟩ := r
  refine ⟨d,p,by simp [gap,h],?_,?_⟩
  · simp only [gap,h,mul_zero,zero_add,mul_left_comm (2:ℤ) (k:ℤ)]
    exact dvd_mul_of_dvd_right a _
  · simp only [gap,h,mul_zero,zero_add,mul_add,mul_left_comm (2:ℤ) (tri k),
      mul_left_comm (2:ℤ) (k-1:ℤ)]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

theorem Refused.impossible (r : Refused x) (y z : Row) (unit : det x y z = 1) : False := by
  obtain ⟨d,p,h,a,b⟩ := r
  have dv : d ∣ 2*det x y z := by
    simp only [det,h,zero_mul,zero_add,mul_add,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  rw [unit,mul_one] at dv
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) dv
  omega

theorem ready1 : Ready (0,2,1) (3,3,1) := by
  constructor <;> first | decide | unfold Three; decide

theorem ready2 : Ready (0,4,3) (9,15,7) := by
  constructor <;> first | decide | unfold Three; decide

private theorem past (h : Ready x y) (hk : 3 ≤ k) :
    Orbit (gap k x) (gap k y) := by
  have e := high_next h hk
  exact .growing (advance_ready h (by omega) e) e

theorem Orbit.step (h : Orbit x y) (hk : 2 ≤ k) : Orbit (gap k x) (gap k y) := by
  cases h with
  | empty =>
    by_cases two : k=2
    · subst k
      exact Orbit.first
    refine .rejected ⟨k,by omega,by simp [gap],?_,?_⟩
    · simp [gap]
    · simp only [gap,mul_zero,mul_one,add_zero,zero_add]
      exact ⟨k-1,twice k⟩
  | first =>
    by_cases two : k=2
    · subst k
      exact Orbit.again
    exact past ready1 (by omega)
  | again =>
    by_cases two : k=2
    · subst k
      have e : 0 < excess (gap 2 (0,4,3)) (gap 2 (9,15,7)) := by decide
      exact .growing (advance_ready ready2 le_rfl e) e
    exact past ready2 (by omega)
  | growing h e =>
    have p := large_next h hk e.le
    exact .growing (advance_ready h hk p) p
  | rejected r => exact .rejected (r.step _)

def opposite (v : Row) : Row := (-v.1,-v.2.1,-v.2.2)

private theorem commutes (k : ℕ) (x : Row) : opposite (gap k x) = gap k (opposite x) := by
  simp [opposite,gap]
  constructor <;> ring

theorem pair {s r : ℕ} (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r) :
    Orbit (opposite (lead (wt r+1) r)) (lead (wt r+1) (2^s+r)) := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using bound
    subst r
    exact Orbit.empty
  | succ s ih =>
    rw [pow_succ] at bound width
    have H : r / 2 < 2^s := by omega
    have W : s=0 ∨ 2^s ≤ 2*(r/2) := by
      cases s with
      | zero => exact Or.inl rfl
      | succ t => rw [pow_succ] at width ⊢; omega
    let n := r/2
    have hq : wt (2^s+n) = wt n+1 := by
      simpa [stretch] using stretch_weight H 0
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · have eq : r = 2*n := by unfold n; omega
      have nz : n ≠ 0 := by
        have := Nat.two_pow_pos s
        omega
      have p := wt_positive nz
      rw [eq,wt_even,pow_succ',← mul_add,lead_zero _ (by omega : 0 < wt n+1),
        lead_zero _ (by omega : 0 < wt n+1),commutes]
      exact (ih H W).step (by omega)
    · have eq : r = 2*n+1 := by unfold n; omega
      rw [eq,wt_odd,pow_succ',← add_assoc,← mul_add,
        lead_one (by omega : wt n ≤ wt n+1),lead_one hq.le]
      exact ih H W

end WordBases.Window.Head
