module
public import WordBases.ThirdCross

/-! Once a second suffix zero has been read, the normalized pair
excludes a pure fixed row. This remains true under all further zeros. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {u v y z : Row} {k : ℕ}

structure Ahead (u v : Row) : Prop where
  zero : u.1=0
  pos : 1≤u.2.1
  last : 1≤u.2.2
  high : 2≤v.1
  nonnegative : 0≤v.2.1
  spread : 0<excess u v

theorem nextAhead (k : ℕ) (hk : 3≤k) (e : u.1=0) (r : 1≤u.2.1)
    (s : 1≤u.2.2) (p : 2≤v.1) (q : 0≤v.2.1)
    (d : 0<area u v) (l : -3≤excess u v) : Ahead (gap k u) (gap k v) := by
  have g : 3≤(k:ℤ) := by omega
  have t : 3≤tri k := by
    obtain ⟨i,e⟩ : ∃ i, k=i+3 := ⟨k-3,by omega⟩
    rw [e]; exact tri_grows i 3
  have m := (tri_min (k:=k) (by omega)).2
  have f := mul_le_mul_of_nonneg_left r (show 0≤(k:ℤ) by omega)
  have m1 := mul_le_mul_of_nonneg_left p (show 0≤tri (k+1) by omega)
  have m2 := mul_le_mul_of_nonneg_left r (show 0≤tri k by omega)
  have m3 := mul_le_mul_of_nonneg_left s (show 0≤(k:ℤ)-1 by omega)
  have m4 := mul_le_mul_of_nonneg_left p (show 0≤(k:ℤ)+1 by omega)
  have m5 := mul_nonneg (show 0≤(k:ℤ) by omega) q
  constructor
  · simp [gap,e]
  · simp only [gap,e,mul_zero,zero_add]; omega
  · simp only [gap,e,mul_zero,zero_add]; omega
  · simp only [gap]; omega
  · simp only [gap]; omega
  · have l₁ := mul_le_mul_of_nonneg_left l (show 0≤3*(k:ℤ) by omega)
    have l₂ := mul_nonneg (show 0≤3*(k:ℤ)*(k-2:ℤ) by nlinarith) d.le
    have j : 6≤3*(k-1:ℤ)*u.2.2+tri k*u.2.1-3 := by linarith
    have l₃ := mul_le_mul_of_nonneg_left j (show 0≤tri (k+1)*v.1 by omega)
    linarith only [advance_excess k u v e,l₁,l₂,l₃,m1,m,g]

theorem openAhead (h : 3≤k) : Ahead (gap k (0,1,1)) (gap k (2,3,2)) :=
  nextAhead k h rfl le_rfl le_rfl le_rfl (by decide) (by decide) (by decide)

theorem Ahead.next (h : Ahead u v) (hk : 3≤k) : Ahead (gap k u) (gap k v) := by
  have d := h.spread
  apply nextAhead k hk h.zero h.pos h.last h.high h.nonnegative _ (by omega)
  unfold excess at d
  linarith [h.pos,h.nonnegative]

private theorem neither_pure (h : Ahead u v) (y : Row) (f : Fixed y)
    (p : det u (1,0,0) y=1) (q : det v (1,0,0) y= -1) : False := by
  simp only [det,zero_mul,one_mul] at p q
  have e : area u v*y.2.1 = u.2.1+v.2.1 := by
    unfold area
    linarith only [congrArg (fun n : ℤ => n*v.2.1) p,congrArg (fun n : ℤ => n*u.2.1) q]
  have d := h.spread
  unfold excess at d
  have pos := h.pos
  have b := h.nonnegative
  have c := f.bounds.middle
  by_cases a : y.2.1=0
  · rw [a,mul_zero] at e; omega
  linarith [mul_le_mul_of_nonneg_left (show 1≤y.2.1 by omega) (show 0≤area u v by omega)]

theorem Ahead.impure (h : Ahead u v) (f : Fixed y) (g : Fixed z)
    (p : det u y z=1) (q : det v y z= -1) :
    y≠(1,0,0) ∧ z≠(1,0,0) := by
  constructor
  · rintro rfl; exact neither_pure h z g p q
  · rintro rfl
    simp only [det,mul_zero,mul_one] at p q
    have e : area u v*y.2.1= -(u.2.1+v.2.1) := by
      unfold area
      linarith only [congrArg (fun n : ℤ => n*v.2.1) p,congrArg (fun n : ℤ => n*u.2.1) q]
    have d := h.spread
    unfold excess at d
    have pos := h.pos
    have b := h.nonnegative
    linarith [mul_nonneg (show 0≤area u v by omega) f.bounds.middle]

theorem Ahead.exclusions (h : Ahead u v) (f : Fixed y) (g : Fixed z)
    (p : det u y z=1) (q : det v y z= -1) :
    (¬ 3∣u.2.1) ∧ ¬ Three v := by
  obtain ⟨a,b⟩ := h.impure f g p q
  refine ⟨?_,fun k => (one_pure (u:=u.2.1) (r:=u.2.2) k f g ?_ q).elim a b⟩
  · intro d
    have c := cross_three f g h.zero p q a b
    have bad : 3 ∣ det u y z := by
      simp only [det,h.zero,zero_mul,zero_add]
      exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_right c _)
    rw [p] at bad; omega
  · simp only [det] at p ⊢
    rw [h.zero] at p
    exact p

end WordBases.Window.Head
