module
public import WordBases.GapPivot

/-! Trace the first zero of the suffix. Apart from the completely
classified pure suffix, only a prefix 110 can remain. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {u v y z : Row} {r s k : ℕ} {a d : ℤ}

def Prefix110 (s r : ℕ) : Prop :=
  ∃ j, s=j+3 ∧ 6*2^j ≤ r ∧ r < 7*2^j

theorem Prefix110.add (h : Prefix110 s r) {b : ℕ} (hb : b≤1) :
    Prefix110 (s+1) (2*r+b) := by
  obtain ⟨j,e,lo,hi⟩ := h
  refine ⟨j+1,by omega,?_⟩
  rw [pow_succ]; omega

def Multiple (d : ℤ) (x : Row) := d ∣ x.1 ∧ d ∣ x.2.1 ∧ d ∣ x.2.2

theorem Multiple.step (t : Multiple d v) (k : ℕ) : Multiple d (gap k v) := by
  refine ⟨dvd_mul_of_dvd_right t.1 _,dvd_add (dvd_mul_of_dvd_right t.1 _)
    (dvd_mul_of_dvd_right t.2.1 _),?_⟩
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right t.1 _)
    (dvd_mul_of_dvd_right t.2.1 _)) (dvd_mul_of_dvd_right t.2.2 _)

theorem Multiple.volume (t : Multiple d v) (y z : Row) : d ∣ det v y z :=
  dvd_add (dvd_add (dvd_mul_of_dvd_left t.1 _) (dvd_mul_of_dvd_left t.2.1 _))
    (dvd_mul_of_dvd_left t.2.2 _)

def Wrong (x : Row) : Prop :=
  ∃ d : ℤ, (¬ d∣6) ∧ x.1=0 ∧ d ∣ 2*x.2.1 ∧ d ∣ 2*x.2.2

theorem Wrong.step (r : Wrong u) (k : ℕ) : Wrong (gap k u) := by
  obtain ⟨d,p,h,a,b⟩ := r
  refine ⟨d,p,by simp [gap,h],?_,?_⟩
  · simp only [gap,h,mul_zero,zero_add,mul_left_comm (2:ℤ) (k:ℤ)]
    exact dvd_mul_of_dvd_right a _
  · simp only [gap,h,mul_zero,zero_add,mul_add,mul_left_comm (2:ℤ) (tri k),
      mul_left_comm (2:ℤ) (k-1:ℤ)]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

theorem Wrong.excludes (r : Wrong u) (p : det u y z=3) : False := by
  obtain ⟨d,nd,h,e,b⟩ := r
  have hv : d ∣ 2*det u y z := by
    simp only [det,h,zero_mul,zero_add,mul_add,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left b _)
  rw [p] at hv
  exact nd hv

inductive History (s r : ℕ) : Row → Row → Prop
  | pure (len : wt r=s) (code : r+1=2^s) : History s r (0,1,0) (1,0,0)
  | first : History s r (0,2,1) (3,3,1)
  | again : History s r (0,4,3) (9,15,7)
  | growing {x y} (h : Ready x y) (e : 0 < excess x y) : History s r x y
  | bad {x y} (h : Wrong x) : History s r x y
  | six {x y} (h : Multiple 7 y) : History s r x y
  | three {x y} (p : Prefix110 s r) (d : Multiple 2 y) : History s r x y

theorem History.one (h : History s r u v) : History (s+1) (2*r+1) u v := by
  cases h with
  | pure l c => exact .pure (by rw [wt_odd,l]) (by rw [pow_succ]; omega)
  | first => exact .first
  | again => exact .again
  | growing p e => exact .growing p e
  | bad p => exact .bad p
  | six p => exact .six p
  | three p h => exact .three (p.add (by decide)) h

theorem History.zero (h : History s r u v) (hk : 2≤k) (height : k=wt r+1) :
    History (s+1) (2*r) (gap k u) (gap k v) := by
  cases h with
  | pure l c =>
    by_cases two : k=2
    · rw [two]; exact .first
    by_cases three : k=3
    · rw [three]
      obtain ⟨rfl,rfl⟩ : s=2 ∧ r=3 := by
        have := show s=2 by omega
        rw [this] at c
        norm_num at c
        omega
      exact .three ⟨0,by decide⟩ (by unfold Multiple; decide)
    by_cases six : k=6
    · rw [six]; exact .six (by unfold Multiple; decide)
    have nd : ¬ (k:ℤ) ∣ 6 := by
      intro h
      have := Int.le_of_dvd (by decide : (0:ℤ)<6) h
      rcases (show k=4 ∨ k=5 by omega) with rfl|rfl <;> simp at h
    refine .bad ⟨k,nd,by simp [gap],?_,?_⟩
    · simp [gap]
    · simp only [gap,mul_zero,mul_one,add_zero,zero_add]
      exact ⟨k-1,twice k⟩
  | first =>
    by_cases e : k=2
    · rw [e]; exact .again
    have g := high_next ready1 (show 3≤k by omega)
    exact .growing (advance_ready ready1 hk g) g
  | again =>
    by_cases e : k=2
    · rw [e]
      have g : 0<excess (gap 2 (0,4,3)) (gap 2 (9,15,7)) := by decide
      exact .growing (advance_ready ready2 le_rfl g) g
    have g := high_next ready2 (show 3≤k by omega)
    exact .growing (advance_ready ready2 hk g) g
  | growing p e =>
    have g := large_next p hk e.le
    exact .growing (advance_ready p hk g) g
  | bad p => exact .bad (p.step k)
  | six p => exact .six (p.step k)
  | three p d => exact .three (p.add (b:=0) (by decide)) (d.step k)

private theorem switchGap (k : ℕ) (x : Row) : opposite (gap k x) = gap k (opposite x) := by
  simp [opposite,gap]
  constructor <;> ring

theorem history {s r : ℕ} (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r) :
    History s r (opposite (lead (wt r+1) r)) (lead (wt r+1) (2^s+r)) := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using bound
    subst r
    exact .pure rfl rfl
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
        lead_zero _ (by omega : 0 < wt n+1),switchGap]
      exact (ih H W).zero (by omega) rfl
    · have eq : r = 2*n+1 := by unfold n; omega
      rw [eq,wt_odd,pow_succ',← add_assoc,← mul_add,
        lead_one (by omega : wt n ≤ wt n+1),lead_one hq.le]
      exact (ih H W).one

end WordBases.Window.Head
