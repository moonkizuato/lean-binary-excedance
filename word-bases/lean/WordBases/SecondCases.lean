module
public import WordBases.SecondShape

/-! An equal-weight unit triple with at least two double-zero words
has last zero heights 1, 2 and 2, in a suitable order. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {h x y z i j : ℕ} {u v w : Row}

private theorem Unit3.not_three (e : Unit3 u v w) (a : Three u) (b : Three v) : False := by
  rcases e with p|p
  · exact a.impossible b w p
  exact b.impossible a w (by unfold det at p ⊢; linarith)

private theorem Unit3.not_even (e : Unit3 u v w) (a : 2∣u.1) (b : 2∣v.1) (c : 2∣w.1) :
    False := by
  have d : 2∣det u v w := by
    unfold det
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left a _)
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right c _) (dvd_mul_of_dvd_left b _)) _))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_right c _)) _)
  unfold Unit3 at e
  omega

private theorem ex (i : ℕ) : 2∣(gap i A).1 :=
  dvd_mul_of_dvd_right (show (2:ℤ)∣A.1 by decide) _
private theorem ew (i : ℕ) : 2∣(gap i C).1 :=
  dvd_mul_of_dvd_right (show (2:ℤ)∣C.1 by decide) _
private theorem ty (i : ℕ) : Three (gap i B) := (show Three B by unfold Three; decide).gapped i
private theorem tw (i : ℕ) : Three (gap i C) := (show Three C by unfold Three; decide).gapped i

def Class (h n : ℕ) := Plain h n ∨ Long h n

theorem classify (w : wt x=h) (c : x<2^(h+2)) (p : PrimitiveRow (lead h x)) :
    Class h x := by
  subst h
  by_cases s : x<2^(wt x+1)
  · exact .inl (one_zero x s p)
  exact .inr (two_zeros x c (by omega) p)

def Ended (x y z : ℕ) := x%2=1 ∧ y%2=1 ∧ z%2=1
theorem Ended.swap (p : Ended x y z) : Ended y x z := ⟨p.2.1,p.1,p.2.2⟩
theorem Ended.rot (p : Ended x y z) : Ended y z x := ⟨p.2.1,p.2.2,p.1⟩

private theorem ordered (hi : 3≤h) (a : 1 ≤ i) (b : i < j) (p : Last h x i A)
    (q : Last h y j A) (r : Class h z) (e : Unit3 (lead h x) (lead h y) (lead h z)) :
    Ended x y z := by
  rw [p.1,q.1] at e
  rcases r with (⟨_,t⟩|t|⟨_,t⟩|⟨_,t⟩)|r
  · rw [t] at e
    exact (no_pxx a b e.rot.rot).elim
  · rw [t] at e
    exact (e.not_even (ex i) (ex j) (by decide)).elim
  · rw [t] at e
    exact (no_bxx a b e.rot.rot).elim
  · rw [t] at e
    exact (e.not_even (ex i) (ex j) (by decide)).elim
  cases r with
  | x c t =>
    rw [t.1] at e
    exact (e.not_even (ex i) (ex j) (ex _)).elim
  | y c t =>
    rw [t.1] at e
    obtain ⟨s,m,n⟩ := xxy i j _ a b c e
    exact ⟨p.2 (by omega),q.2 (by omega),t.2 (by omega)⟩
  | w c t =>
    rw [t.1] at e
    exact (e.not_even (ex i) (ex j) (ew _)).elim

private theorem xx (hi : 3≤h) (a : 1 ≤ i) (b : 1 ≤ j) (p : Last h x i A)
    (q : Last h y j A) (r : Class h z) (e : Unit3 (lead h x) (lead h y) (lead h z)) :
    Ended x y z := by
  rcases lt_trichotomy i j with c|rfl|c
  · exact ordered hi a c p q r e
  · rw [p.1,q.1] at e
    have t : det (gap i A) (gap i A) (lead h z)=0 := by unfold det; ring
    unfold Unit3 at e
    omega
  exact (ordered hi b c q p r e.swap).swap

private theorem xy (hi : 3≤h) (a : 1 ≤ i) (b : 2 ≤ j) (p : Last h x i A)
    (q : Last h y j B) (r : Class h z) (e : Unit3 (lead h x) (lead h y) (lead h z)) :
    Ended x y z := by
  have d := e
  rw [p.1,q.1] at d
  rcases r with (⟨_,t⟩|t|⟨_,t⟩|⟨_,t⟩)|r
  · rw [t] at d
    exact (no_pxy a b d.rot.rot).elim
  · rw [t] at d
    exact (no_axy a b d.rot.rot).elim
  · rw [t] at d
    exact (d.rot.not_three (ty j) (by unfold Three; decide)).elim
  · rw [t] at d
    exact (d.rot.not_three (ty j) (by unfold Three; decide)).elim
  cases r with
  | x c t => exact (xx hi c a t p (.inr (.y b q)) e.rot.rot).rot
  | y c t =>
    rw [t.1] at d
    exact (d.rot.not_three (ty j) (ty _)).elim
  | w c t =>
    rw [t.1] at d
    exact (d.rot.not_three (ty j) (tw _)).elim

private theorem xw (a : 1 ≤ i) (b : 5 ≤ j) (p : Last h x i A)
    (q : Last h y j C) (r : Class h z) (e : Unit3 (lead h x) (lead h y) (lead h z)) :
    False := by
  rw [p.1,q.1] at e
  rcases r with (⟨_,t⟩|t|⟨_,t⟩|⟨_,t⟩)|r
  · rw [t] at e
    exact no_pxw a b e.rot.rot
  · rw [t] at e
    exact e.not_even (ex i) (ew j) (by decide)
  · rw [t] at e
    exact e.rot.not_three (tw j) (by unfold Three; decide)
  · rw [t] at e
    exact e.rot.not_three (tw j) (by unfold Three; decide)
  cases r with
  | x c t =>
    rw [t.1] at e
    exact e.not_even (ex i) (ew j) (ex _)
  | y c t =>
    rw [t.1] at e
    exact e.rot.not_three (tw j) (ty _)
  | w c t =>
    rw [t.1] at e
    exact e.rot.not_three (tw j) (tw _)

theorem two_long (hi : 3≤h) (p : Long h x) (q : Long h y) (r : Class h z)
    (e : Unit3 (lead h x) (lead h y) (lead h z)) : Ended x y z := by
  cases p <;> cases q
  · rename_i i a p j b q
    exact xx hi a b p q r e
  · rename_i i a p j b q
    exact xy hi a b p q r e
  · rename_i i a p j b q
    exact (xw a b p q r e).elim
  · rename_i i a p j b q
    exact (xy hi b a q p r e.swap).swap
  · rename_i i a p j b q
    rw [p.1,q.1] at e
    exact (e.not_three (ty _) (ty _)).elim
  · rename_i i a p j b q
    rw [p.1,q.1] at e
    exact (e.not_three (ty _) (tw _)).elim
  · rename_i i a p j b q
    exact (xw b a q p r e.swap).elim
  · rename_i i a p j b q
    rw [p.1,q.1] at e
    exact (e.not_three (tw _) (ty _)).elim
  · rename_i i a p j b q
    rw [p.1,q.1] at e
    exact (e.not_three (tw _) (tw _)).elim

end Second

end WordBases.Window.Head
