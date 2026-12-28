module
public import WordBases.ThirdAdvance

/-! Necessary congruences at the next suffix zero. Each exclusion
survives further simultaneous integer row transformations. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {u v y z : Row} {k : ℕ}

def diff (x y : Row) : Row := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)

theorem diff_gap (k : ℕ) (x y : Row) :
    gap k (diff x y) = diff (gap k x) (gap k y) := by
  simp only [gap,diff,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

inductive Rejected (u v : Row) : Prop
  | left (h : Multiple 2 u)
  | right (h : Multiple 2 v)
  | same (h : Multiple 4 (diff u v))
  | low (h : 3∣u.2.1)
  | high (h : Three v)

theorem Rejected.next (r : Rejected u v) (e : u.1=0) (k : ℕ) :
    Rejected (gap k u) (gap k v) := by
  cases r with
  | left d => exact .left (d.step _)
  | right d => exact .right (d.step _)
  | same d => exact .same (by rw [← diff_gap]; exact d.step _)
  | low d =>
    apply Rejected.low
    simp only [gap,e,mul_zero,zero_add]
    exact dvd_mul_of_dvd_right d _
  | high d => exact .high (d.gapped _)

theorem Rejected.finish (r : Rejected u v) (h : Ahead u v) (f : Fixed y) (g : Fixed z)
    (p : det u y z=1) (q : det v y z= -1) : False := by
  cases r with
  | left d => have b := d.volume y z; rw [p] at b; omega
  | right d => have b := d.volume y z; rw [q] at b; omega
  | same d =>
    have b := d.volume y z
    have e : det (diff u v) y z=2 := by
      simp only [det,diff] at p q ⊢
      linarith
    rw [e] at b
    omega
  | low d => exact (h.exclusions f g p q).1 d
  | high d => exact (h.exclusions f g p q).2 d

private theorem even_height (e : 2∣k) :
    Rejected (gap k (0,1,1)) (gap k (2,3,2)) := by
  have d : 2 ∣ (k:ℤ) := by omega
  by_cases b : 2∣tri k
  · apply Rejected.right
    simp only [Multiple,gap]
    omega
  · apply Rejected.left
    simp only [Multiple,gap,mul_one,mul_zero,zero_add]
    omega

private theorem height_one (e : k%4=1) :
    Multiple 4 (diff (gap k (0,1,1)) (gap k (2,3,2))) := by
  have a : 4 ∣ (k-1:ℤ) := by omega
  have b : 2 ∣ (k+1:ℤ) := by omega
  have c := dvd_mul_of_dvd_right a (k:ℤ)
  rw [← twice] at c
  have d := dvd_mul_of_dvd_left b (tri k)
  rw [← common] at d
  have t : tri (k+1)=tri k+k := rfl
  simp only [Multiple,diff,gap,mul_one,mul_zero,zero_add]
  omega

private theorem height_two (e : k%3=2) : Three (gap k (2,3,2)) := by
  have a : 3 ∣ (k+1:ℤ) := by omega
  have b := dvd_mul_of_dvd_right a (k:ℤ)
  have c := twice (k+1)
  push_cast at c
  simp only [Three,gap]
  rw [show tri (k+1)*2=k*(k+1:ℤ) by linarith]
  omega

theorem next_residue (k : ℕ) :
    k%12=7 ∨ Rejected (gap k (0,1,1)) (gap k (2,3,2)) := by
  by_cases e : 2∣k
  · exact .inr (even_height e)
  by_cases h : k%4=1
  · exact .inr (.same (height_one h))
  by_cases m : 3∣k
  · right
    apply Rejected.low
    simp [gap]
    omega
  by_cases n : k%3=2
  · exact .inr (.high (height_two n))
  left
  omega

end WordBases.Window.Head
