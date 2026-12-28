module
public import WordBases.SecondRows

/-! Separation of the remaining two-zero rows by determinant sign.
All polynomial inequalities here are coefficientwise after translation. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {k l : ℤ} {i j : ℕ}

private def Wide (u v w : Row) := 24≤det u v w ∨ det u v w≤ -24

private theorem eliminate {u v w : Row} (e : Unit3 u v w)
    (h : Wide (stretch u) (stretch v) (stretch w)) : False := by
  have := e.scaled_ne
  unfold Wide at h
  omega

private theorem pxx (a : 1≤k) (b : k<l) : Wide (stretch P) (X k) (X l) := by
  obtain ⟨y,g,rfl⟩ := shift (show k+1≤l by omega)
  obtain ⟨x,h,rfl⟩ := shift a
  left
  apply sub_nonneg.mp
  simp only [det,stretch,P,X]
  ring_nf
  positivity

private theorem bxx (a : 1≤k) (b : k<l) : Wide (stretch B) (X k) (X l) := by
  by_cases s : k=1
  · subst k
    by_cases c : l≤3
    · have : l=2 ∨ l=3 := by omega
      rcases this with rfl|rfl <;> left <;> decide
    obtain ⟨y,g,rfl⟩ := shift (show 4≤l by omega)
    right
    apply sub_nonneg.mp
    simp only [det,stretch,B,X]
    ring_nf
    positivity
  obtain ⟨y,g,rfl⟩ := shift (show k+1≤l by omega)
  obtain ⟨x,h,rfl⟩ := shift (show 2≤k by omega)
  left
  apply sub_nonneg.mp
  simp only [det,stretch,B,X]
  ring_nf
  positivity

private theorem pxy (a : 2≤k) (b : 2≤l) : Wide (stretch P) (X k) (Y l) := by
  by_cases c : k≤l
  · obtain ⟨y,g,rfl⟩ := shift c
    obtain ⟨x,h,rfl⟩ := shift a
    left
    apply sub_nonneg.mp
    simp only [det,stretch,P,X,Y]
    ring_nf
    positivity
  obtain ⟨y,g,rfl⟩ := shift (show l+1≤k by omega)
  obtain ⟨x,h,rfl⟩ := shift b
  right
  apply sub_nonneg.mp
  simp only [det,stretch,P,X,Y]
  ring_nf
  positivity

private theorem axy (a : 2≤k) (b : 2≤l) : Wide (stretch A) (X k) (Y l) := by
  by_cases c : k≤l
  · obtain ⟨y,g,rfl⟩ := shift c
    obtain ⟨x,h,rfl⟩ := shift a
    left
    apply sub_nonneg.mp
    simp only [det,stretch,A,X,Y]
    ring_nf
    positivity
  obtain ⟨y,g,rfl⟩ := shift (show l+1≤k by omega)
  obtain ⟨x,h,rfl⟩ := shift b
  right
  apply sub_nonneg.mp
  simp only [det,stretch,A,X,Y]
  ring_nf
  positivity

private theorem pxw (a : 2≤k) (b : 5≤l) : Wide (stretch P) (X k) (W l) := by
  by_cases c : k≤l
  · obtain ⟨y,g,rfl⟩ := shift c
    obtain ⟨x,h,rfl⟩ := shift a
    left
    apply sub_nonneg.mp
    simp only [det,stretch,P,X,W]
    ring_nf
    positivity
  by_cases s : k≤l+2
  · have : k=l+1 ∨ k=l+2 := by omega
    rcases this with rfl|rfl <;> obtain ⟨x,h,rfl⟩ := shift b <;> left <;>
      apply sub_nonneg.mp <;> simp only [det,stretch,P,X,W] <;> ring_nf <;> positivity
  obtain ⟨y,g,rfl⟩ := shift (show l+3≤k by omega)
  obtain ⟨x,h,rfl⟩ := shift b
  right
  apply sub_nonneg.mp
  simp only [det,stretch,P,X,W]
  ring_nf
  positivity

theorem no_pxx (a : 1 ≤ i) (b : i < j)
    (e : Unit3 P (gap i A) (gap j A)) : False := by
  apply eliminate e
  rw [sx,sx]
  exact pxx (by omega) (by omega)

theorem no_bxx (a : 1 ≤ i) (b : i < j)
    (e : Unit3 B (gap i A) (gap j A)) : False := by
  apply eliminate e
  rw [sx,sx]
  exact bxx (by omega) (by omega)

theorem no_pxy (a : 1 ≤ i) (b : 2 ≤ j)
    (e : Unit3 P (gap i A) (gap j B)) : False := by
  by_cases h : i=1
  · subst i
    change Unit3 P (4,3,0) _ at e
    norm_num [Unit3,det,P] at e
    omega
  apply eliminate e
  rw [sx,sy]
  exact pxy (by omega) (by omega)

theorem no_axy (a : 1 ≤ i) (b : 2 ≤ j)
    (e : Unit3 A (gap i A) (gap j B)) : False := by
  by_cases h : i=1
  · subst i
    change Unit3 A (4,3,0) _ at e
    norm_num [Unit3,det,A] at e
    omega
  apply eliminate e
  rw [sx,sy]
  exact axy (by omega) (by omega)

theorem no_pxw (a : 1 ≤ i) (b : 5 ≤ j)
    (e : Unit3 P (gap i A) (gap j C)) : False := by
  by_cases h : i=1
  · subst i
    change Unit3 P (4,3,0) _ at e
    norm_num [Unit3,det,P] at e
    omega
  apply eliminate e
  rw [sx,sw]
  exact pxw (by omega) (by omega)

end Second

end WordBases.Window.Head
