module
public import WordBases.EndValues

/-! A single light word. All omitted-index tests in the residual small
rectangle are decided by the kernel. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {n w a b : ℕ}

def Rim (d i : ℕ) := i=1 ∨ i=2 ∨ i+2=d ∨ i+1=d

private theorem small_common (t : ℕ) (r : Rim (n+7) t) :
    (↑(n+7):ℤ) ∣ 2*((n+7).choose t:ℤ) := by
  have two : (↑(n+7):ℤ) ∣ 2*((n+7).choose 2:ℤ) := by
    refine ⟨(↑(n+7-1):ℤ),?_⟩
    rw [mul_comm,show (2:ℤ)=↑(2:ℕ) from rfl,← Nat.cast_mul,twice_two,Nat.cast_mul]
  rcases r with rfl|rfl|h|h
  · rw [Nat.choose_one_right];exact dvd_mul_left _ _
  · exact two
  · rw [Nat.choose_symm_of_eq_add h.symm];exact two
  rw [Nat.choose_symm_of_eq_add h.symm,Nat.choose_one_right]
  exact dvd_mul_left _ _

private theorem first_last (e : Ends (n+7) a b)
    (u : (monoScore (n+3) w a b).natAbs=1) : b=n+7 := by
  by_contra ne
  have p : Rim (n+7) a := by unfold Rim;unfold Ends at e;omega
  have q : Rim (n+7) b := by unfold Rim;unfold Ends at e;omega
  have g : (↑(n+7):ℤ) ∣ 2*monoScore (n+3) w a b := by
    rw [monoScore,mul_sub,← mul_assoc,← mul_assoc]
    exact dvd_sub (dvd_mul_of_dvd_left (small_common a p) _)
      (dvd_mul_of_dvd_left (small_common b q) _)
  obtain ⟨z,h⟩ := g
  have d := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_mul,u,Int.natAbs_natCast,mul_one] at d
  have r : n+7∣2 := ⟨z.natAbs,d⟩
  have := Nat.le_of_dvd (by decide) r
  omega

private theorem residual_first :
    ∀ n : Fin 4, ∀ a : Fin 7, ∀ w : Fin 7,
    3≤a.val → a.val+4≤n.val+7 →
    (w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=6) →
      (entry (n.val+3) w.val a.val).natAbs≠1 := by
  decide +kernel

private theorem first_range (p : 0<a) (q : a<n+7) (e : Ends (n+7) a (n+7))
    (u : AllowedNode w) (s : (entry (n+3) w a).natAbs=1) :
    a=1 ∨ a=2 ∨ a=n+4 ∨ a=n+5 ∨ a=n+6 := by
  by_contra ne
  unfold Ends at e
  have h : n<4 ∧ a<7 ∧ 3≤a ∧ a+4≤n+7 := by omega
  have a1 : w<7 := by unfold AllowedNode at u;omega
  exact residual_first ⟨n,h.1⟩ ⟨a,h.2.1⟩ ⟨w,a1⟩ h.2.2.1 h.2.2.2 u s

def FirstMatch (n w a b : ℕ) : Prop :=
  b=n+7 ∧ ((w=1 ∧ a=n+4) ∨ (w=2 ∧ a=n+5) ∨ (w=3 ∧ a=n+6))

set_option maxHeartbeats 800000 in
theorem first_match (p : 0<a) (q : a<b) (e : Ends (n+7) a b)
    (u : AllowedNode w) (s : (monoScore (n+3) w a b).natAbs=1) :
    FirstMatch n w a b := by
  have eq := first_last e s
  subst b
  have z : entry (n+3) w (n+7)=0 := by
    simp [entry,Nat.choose_eq_zero_of_lt (show n+4<n+7 by omega),
      Nat.choose_eq_zero_of_lt (show n+5<n+7 by omega)]
  rw [monoScore,z,Nat.choose_self,Nat.cast_one,mul_zero,one_mul,zero_sub,Int.natAbs_neg] at s
  have t : twiceValue n w a=2 ∨ twiceValue n w a= -2 := by unfold twiceValue;omega
  refine ⟨rfl,?_⟩
  have sq := sq_nonneg (n:ℤ)
  rcases first_range p q e u s with rfl|rfl|rfl|rfl|rfl <;>
    rcases u with rfl|rfl|rfl|rfl <;>
    simp only [val1,val2,valBack2,valBack1,valBack0,line1,line2,line3,line6] at t <;>
    ring_nf at t <;> omega

end WordBases.Pieces.WindowPoly
