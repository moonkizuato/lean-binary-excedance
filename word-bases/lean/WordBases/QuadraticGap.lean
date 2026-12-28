module
public import WordBases.TwoNear

/-! A signed division for two rows with first zero at height one.
The distance d between their last zeros is one or two. With k the earlier
height and k+v the last zero in the third row, d*test is four times the
ordinary determinant. The quadratic pivot is integral. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {k v d : ℤ}

def pivot (d v : ℤ) := 2*v^2+(3-2*d)*v+1-2*d

def scale (d k v : ℤ) :=
  2*(k+1)*(k+1+d)*(k+1+v)+6*(k+1)+2*d+2*v+3

def tail (d k v : ℤ) :=
  (4*d+2-8*v)*k^2+(4*d^2+12*d-3-(8*d+20)*v)*k+8*d^2+10*d-27-(10*d+23)*v

def test (d k v : ℤ) := (pivot d v-k)*scale d k v+tail d k v

theorem shift {a b : ℤ} (h : a≤b) : ∃ x : ℤ, 0≤x ∧ b=a+x := ⟨b-a,by omega,by omega⟩

private theorem positive (e : d=1 ∨ d=2) (a : 1≤k) (b : 2≤k+v) :
    0≤scale d k v := by
  unfold scale
  have : 0≤2*(k+1)*(k+1+d)*(k+1+v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega)) (by omega)
  omega

private theorem far (e : d=1 ∨ d=2) (a : 1≤k) (b : 5≤v) (c : k≤4*v) :
    5≤test d k v := by
  have m : 0≤2*k^3*(4*v-k) := mul_nonneg (by positivity) (by omega)
  have t : 0≤test d k v-2*k^3*(4*v-k)-5 := by
    obtain ⟨x,u,rfl⟩ := shift b
    rcases e with rfl|rfl <;> unfold test pivot scale tail <;> ring_nf <;> positivity
  omega

private theorem right (e : d=1 ∨ d=2) (b : 2≤v) (c : 4*v≤k) :
    tail d k v ≤ -5 ∧ 5≤scale d k v+tail d k v := by
  obtain ⟨y,w,rfl⟩ := shift c
  obtain ⟨x,u,rfl⟩ := shift b
  constructor
  · apply sub_nonneg.mp
    rcases e with rfl|rfl <;> unfold tail <;> ring_nf <;> positivity
  apply sub_nonneg.mp
  rcases e with rfl|rfl <;> unfold scale tail <;> ring_nf <;> positivity

private theorem left_tail (e : d=1 ∨ d=2) (a : 1≤k) (b : v≤ -1) :
    5≤tail d k v := by
  obtain ⟨y,w,rfl⟩ := shift a
  obtain ⟨x,u,rfl⟩ : ∃ x : ℤ, 0≤x ∧ v= -1-x := ⟨-1-v,by omega,by omega⟩
  apply sub_nonneg.mp
  rcases e with rfl|rfl <;> unfold tail <;> ring_nf <;> positivity

private theorem left_gap (e : d=1 ∨ d=2) (b : v≤ -4) (c : pivot d v+1≤k) :
    5≤scale d k v-tail d k v := by
  obtain ⟨y,w,rfl⟩ := shift c
  obtain ⟨x,u,rfl⟩ : ∃ x : ℤ, 0≤x ∧ v= -4-x := ⟨-4-v,by omega,by omega⟩
  apply sub_nonneg.mp
  rcases e with rfl|rfl <;> unfold scale tail pivot <;> ring_nf <;> positivity

private theorem outer (e : d=1 ∨ d=2) (a : 20≤k) (b : -3≤v) :
    5≤scale d k v-tail d k v := by
  obtain ⟨y,w,rfl⟩ := shift a
  obtain ⟨x,u,rfl⟩ := shift b
  apply sub_nonneg.mp
  rcases e with rfl|rfl <;> unfold scale tail <;> ring_nf <;> positivity

private theorem middle (e : d=1 ∨ d=2) (a : 20≤k) (b : v=0 ∨ v=1) :
    test d k v ≤ -5 := by
  obtain ⟨y,w,rfl⟩ := shift a
  apply sub_nonneg.mp
  rcases e with rfl|rfl <;> rcases b with rfl|rfl <;>
    unfold test pivot scale tail <;> ring_nf <;> positivity

set_option maxHeartbeats 1000000 in
private theorem small : ∀ i : Fin 19, ∀ j : Fin 8, ∀ r : Fin 2,
    let k : ℤ := i.val+1
    let v : ℤ := j.val-3
    let d : ℤ := r.val+1
    2≤k+v → -4≤test d k v → test d k v≤4 → k=1 ∧ v=1 ∧ d=1 := by
  decide +kernel

theorem quadratic_gap (e : d=1 ∨ d=2) (a : 1≤k) (b : 2≤k+v)
    (lo : -4≤test d k v) (hi : test d k v≤4) : k=1 ∧ v=1 ∧ d=1 := by
  by_cases box : k≤19 ∧ -3≤v ∧ v≤4
  · have u := small ⟨(k-1).toNat,by omega⟩ ⟨(v+3).toNat,by omega⟩ ⟨(d-1).toNat,by omega⟩
    dsimp only at u
    rw [show ((k-1).toNat:ℤ)+1=k by omega,show ((v+3).toNat:ℤ)-3=v by omega,
      show ((d-1).toNat:ℤ)+1=d by omega] at u
    exact u b lo hi
  have g := positive e a b
  by_cases pos : 2≤v
  · by_cases big : 4*v≤k
    · obtain ⟨m,n⟩ := right e pos big
      unfold test at lo hi
      by_cases step : pivot d v≤k
      · have := mul_nonpos_of_nonpos_of_nonneg (show pivot d v-k≤0 by omega) g
        omega
      have := le_mul_of_one_le_left g (show 1≤pivot d v-k by omega)
      omega
    have := far (v:=v) e a (by omega) (by omega)
    omega
  by_cases neg : v≤ -1
  · have t := left_tail e a neg
    unfold test at lo hi
    by_cases step : k≤pivot d v
    · have := mul_nonneg (show 0≤pivot d v-k by omega) g
      omega
    have r : 5≤scale d k v-tail d k v := by
      by_cases l : v≤ -4
      · exact left_gap e l (by omega)
      exact outer e (by omega) (by omega)
    have h := mul_le_mul_of_nonneg_right (show pivot d v-k≤ -1 by omega) g
    rw [neg_one_mul] at h
    omega
  have := middle (k:=k) (v:=v) e (by omega) (by omega)
  omega

end Second

end WordBases.Window.Head
