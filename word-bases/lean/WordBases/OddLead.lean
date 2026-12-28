module
public import WordBases.Unchanged

/-! A primitive row with odd leading entry is either the pure row or has
its two leading entries divisible by three. -/
@[expose] public section
namespace WordBases.Window.Head

def Blocked (v : Row) : Prop :=
  ∃ d : ℤ, (¬ d ∣ 6) ∧ d ∣ 6*v.1 ∧ d ∣ 6*v.2.1 ∧ d ∣ 6*v.2.2

def Three (v : Row) : Prop := 3 ∣ v.1 ∧ 3 ∣ v.2.1

theorem Three.gapped {v : Row} (h : Three v) (k : ℕ) : Three (gap k v) :=
  ⟨dvd_mul_of_dvd_right h.1 _,
    dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2 _)⟩

private theorem next_bad {v : Row} (h : Blocked v) (k : ℕ) : Blocked (gap k v) := by
  obtain ⟨d,e,a,b,c⟩ := h
  refine ⟨d,e,?_,?_,?_⟩
  · simp only [gap,mul_left_comm (6:ℤ) (k+1:ℤ)]
    exact dvd_mul_of_dvd_right a _
  · simp only [gap,mul_add,mul_left_comm (6:ℤ) (tri (k+1)),mul_left_comm (6:ℤ) (k:ℤ)]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  · simp only [gap,mul_add,mul_left_comm (6:ℤ) (tetra (k+1)),mul_left_comm (6:ℤ) (tri k),
      mul_left_comm (6:ℤ) (k-1:ℤ)]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _))
      (dvd_mul_of_dvd_right c _)

private theorem first_gap (k : ℕ) :
    (2:ℤ) ∣ (gap (k+2) (1,0,0)).1 ∨ Three (gap (k+2) (1,0,0)) ∨
      Blocked (gap (k+2) (1,0,0)) := by
  cases k with
  | zero => exact .inr (.inl (by unfold Three; decide))
  | succ j =>
    let k := j+3
    by_cases e : (2:ℤ) ∣ (k+1:ℤ)
    · left
      exact dvd_mul_of_dvd_left e _
    right; right
    have bound : 4 ≤ (k+1:ℤ) := by unfold k; omega
    have fail : ¬(k+1:ℤ) ∣ 6 := by
      intro dv
      have lim := Int.le_of_dvd (by decide : (0:ℤ)<6) dv
      have five : (k+1:ℤ) = 5 := by omega
      rw [five] at dv
      exact (show ¬(5:ℤ) ∣ 6 by decide) dv
    change Blocked (gap k (1,0,0))
    refine ⟨k+1,fail,?_,?_,?_⟩
    · simp [gap]
    · simp only [gap,mul_one,mul_zero,add_zero]
      refine ⟨3*k,?_⟩
      have h := twice (k+1)
      push_cast at h
      linarith
    · simp only [gap,mul_one,mul_zero,add_zero]
      exact ⟨2*tri k,by linarith [common k]⟩

theorem Fixed.split {v : Row} (h : Fixed v) :
    v=(1,0,0) ∨ 2 ∣ v.1 ∨ Three v ∨ Blocked v := by
  induction h with
  | low a _ p =>
    rcases p with rfl|p
    · left; decide
    · exact .inr (.inl p)
  | @next v k _ ih =>
    right
    rcases ih with rfl|p|p|p
    · exact first_gap k
    · exact .inl (dvd_mul_of_dvd_right p _)
    · exact .inr (.inl (p.gapped _))
    · exact .inr (.inr (next_bad p _))

theorem Blocked.impossible {v : Row} (b : Blocked v) (x y : Row)
    (unit : det v x y = 1) : False := by
  rcases b with ⟨d,nd,p,q,r⟩
  apply nd
  rw [← mul_one (6:ℤ),← unit,det,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left p _) (dvd_mul_of_dvd_left q _))
    (dvd_mul_of_dvd_left r _)

theorem Three.impossible {v w : Row} (p : Three v) (q : Three w)
    (y : Row) (unit : det v w y = 1) : False := by
  have div : 3 ∣ det v w y := by
    unfold det
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left p.1 _) (dvd_mul_of_dvd_left p.2 _))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left q.1 _) (dvd_mul_of_dvd_left q.2 _)) _)
  rw [unit] at div
  exact (show ¬(3:ℤ) ∣ 1 by decide) div


theorem even_or_pure {x y z : Row} (h : Three x) (f : Fixed y)
    (e : det x y z = -1) : y=(1,0,0) ∨ 2 ∣ y.1 := by
  rcases f.split with p|p|p|p
  · exact .inl p
  · exact .inr p
  · have swap : det y x z = 1 := by unfold det at e ⊢; linarith
    exact (p.impossible h z swap).elim
  · have swap : det y x z = 1 := by unfold det at e ⊢; linarith
    exact (p.impossible x z swap).elim

theorem one_pure {u r : ℤ} {x y z : Row} (h : Three x) (f : Fixed y) (g : Fixed z)
    (l : det (0,u,r) y z = 1) (e : det x y z = -1) :
    y=(1,0,0) ∨ z=(1,0,0) := by
  rcases even_or_pure h f e with ey|ey
  · exact .inl ey
  have rot : det z x y = -1 := by unfold det at e ⊢; linarith
  rcases g.split with p|ez|p|p
  · exact .inr p
  · have div : 2 ∣ det (0,u,r) y z := by
      simp only [det,zero_mul,zero_add]
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ez _) (dvd_mul_of_dvd_left ey _)) _)
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left ey _) (dvd_mul_of_dvd_right ez _)) _)
    rw [l] at div
    exact ((show ¬(2:ℤ) ∣ 1 by decide) div).elim
  · have swap' : det x z y = 1 := by unfold det at e ⊢; linarith
    exact (h.impossible p y swap').elim
  · have swap : det z y x = 1 := by unfold det at rot ⊢; linarith
    exact (p.impossible y x swap).elim

end WordBases.Window.Head
