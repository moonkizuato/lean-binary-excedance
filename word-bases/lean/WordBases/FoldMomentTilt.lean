module
public import WordBases.FoldMomentMix

/-! For a rational cell weight a/b at least one, clear the denominator b^(2n) to obtain a sharp integer inequality. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def weight (a b n h : ℕ) := a^h*b^(n-h)

def mass (a b : ℕ) (v : List ℕ) :=
  ∑ p ∈ fiber v, weight a b (2*v.length) (p.1.length+p.2.length)

def peak (a b n : ℕ) := a^n * majorant (tilt a b n) n

theorem weight_split (a b : ℕ) (x : s≤n) (y : d≤n) :
    weight a b (2*n) (s+d)=weight a b n s*weight a b n d := by
  rw [weight,weight,weight,show 2*n-(s+d)=n-s+(n-d) by omega,pow_add,pow_add]
  ring

theorem weight_le (h : b≤a) (l : s≤n) : weight a b n s ≤ a^n := by
  unfold weight
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h (n-s))).trans
    (by rw [← pow_add,Nat.add_sub_of_le l])

theorem factor (v : List ℕ) (h : b≤a) :
    mass a b v = weight a b v.length (occupied v) * mixture (tilt a b v.length) v := by
  rw [mass,fiber,sum_image (mat_inj _),mixture,mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨u,t⟩ hu
  have s : common u t ≤ v.length := (common_le u t).trans (mem_choices .. |>.mp hu).1.le
  simp only [materialize,height_add hu,weight_split a b (occupied_le v) s,tilt_poly h s]
  rfl

theorem peak_value (h : b≤a) (n) : mass a b (List.replicate n 2)=peak a b n := by
  rw [factor _ h,full,List.length_replicate,mix_value,peak]
  simp [weight]

theorem upper (h : b≤a) (v : List ℕ) : mass a b v ≤ peak a b v.length := by
  rw [factor _ h,peak]
  exact Nat.mul_le_mul (weight_le h (occupied_le _)) (mix_le ..)

theorem maximum (pos : 0<b) (h : b≤a) (v : List ℕ) :
    mass a b v ≤ peak a b v.length ∧
    (mass a b v=peak a b v.length ↔ v=List.replicate v.length 2) := by
  refine ⟨upper h v,?_,fun e => (congrArg (mass a b) e).trans (peak_value h _)⟩
  intro eq
  by_contra ne
  have p : 0<tilt a b v.length 0 := by simp [tilt];positivity
  have wp : 0<a^v.length := pow_pos (lt_of_lt_of_le pos h) _
  rw [factor _ h,peak] at eq
  have z := Nat.mul_lt_mul_of_pos_left (mix_lt p ne) wp
  have u := Nat.mul_le_mul_right (mixture (tilt a b v.length) v)
    (weight_le h (occupied_le v))
  exact (lt_of_le_of_lt u z).ne eq

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
