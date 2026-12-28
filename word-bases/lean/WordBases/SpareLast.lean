module
public import WordBases.SpareSystem

/-! Omitting the last difference gives just one equation. Its
obstruction is the gcd of the binomial coefficients at the holes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Polynomial
variable {M D i j p q a b : ℕ} {H : Finset ℕ}

private theorem bezout (f : ℕ → ℕ) (H : Finset ℕ) :
    ∃ x : ℕ → ℤ, ∑ t ∈ H, (f t:ℤ)*x t=((H.gcd f:ℕ):ℤ) := by
  induction H using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert t H ht ih =>
    obtain ⟨x,hx⟩ := ih
    let A := (f t).gcdA (H.gcd f)
    let B := (f t).gcdB (H.gcd f)
    let y := fun v => if v=t then A else x v*B
    refine ⟨y,?_⟩
    rw [sum_insert ht,gcd_insert]
    have e : ∑ v ∈ H, (f v:ℤ)*y v=((H.gcd f:ℕ):ℤ)*B := by
      rw [← hx,sum_mul]
      apply sum_congr rfl
      intro v hv
      simp [y,show v≠t from fun h => ht (h ▸ hv),mul_assoc]
    rw [e,show y t=A by simp [y]]
    exact (Nat.gcd_eq_gcd_ab (f t) (H.gcd f)).symm

theorem repair_iff (H : Finset ℕ) (M : ℕ) (z : ℤ) :
    (∃ x : ℕ → ℤ, repair H x M=z) ↔ ((H.gcd M.choose:ℕ):ℤ) ∣ z := by
  constructor
  · rintro ⟨x,rfl⟩
    apply Finset.dvd_sum
    intro t ht
    apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (gcd_dvd ht)) _
  rintro ⟨w,rfl⟩
  obtain ⟨x,hx⟩ := bezout M.choose H
  refine ⟨fun t => (-1:ℤ)^(M-t)*x t*w,?_⟩
  rw [← hx,sum_mul]
  apply sum_congr rfl
  intro t _
  have hh : (-1:ℤ)^(M-t)*(-1:ℤ)^(M-t)=1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  unfold signed
  calc
    _ = ((-1:ℤ)^(M-t)*(-1:ℤ)^(M-t))*((M.choose t:ℤ)*x t*w) := by ring
    _ = _ := by rw [hh,one_mul]

theorem last_iff (pos : 0<M) (H : Finset ℕ) :
    Interpolates (visible M H) (M-1) ↔ H.gcd M.choose=1 := by
  rw [system_iff]
  constructor
  · intro h
    obtain ⟨x,e⟩ := h (fun _ => 1)
    have d := (repair_iff H M 1).mp ⟨x,e M (by omega) le_rfl⟩
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)
  intro h g
  obtain ⟨x,e⟩ := (repair_iff H M (g M)).mpr (by rw [h,Nat.cast_one];exact one_dvd _)
  refine ⟨x,?_⟩
  intro i lo hi
  rwa [show i=M by omega]

end WordBases.Pieces.WindowPoly.Spare
