module
public import WordBases.SpareLast
public import Mathlib.Data.Nat.Choose.Lucas

/-! An infinite family immediately beyond the degree cutoff.
Leave out 1 and the two prime-power factors of the diameter. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Polynomial
variable {M D i j p q a b : ℕ} {H : Finset ℕ}

theorem lucas_unit (hp : p.Prime) (hq : q.Prime) (diff : p≠q) (a b : ℕ) :
    ¬p ∣ (p^a*q^b).choose (p^a) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k:=a) (a:=q^b) (b:=1) (p:=p)
  rw [Nat.mul_one,Nat.choose_one_right] at e
  intro h
  exact diff ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow
    ((e.dvd_iff (dvd_refl p)).mp h)))

theorem power_gcd (hp : p.Prime) (hq : q.Prime) (diff : p≠q) (a b : ℕ) :
    ({1,p^a,q^b} : Finset ℕ).gcd (p^a*q^b).choose=1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro r hr h
  have u (t : ℕ) (ht : t ∈ ({1,p^a,q^b} : Finset ℕ)) :
      r ∣ (p^a*q^b).choose t := dvd_trans h (gcd_dvd ht)
  have v := u 1 (by simp)
  rw [Nat.choose_one_right] at v
  rcases hr.dvd_mul.mp v with l|l
  · have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow l)
    subst r
    exact lucas_unit hp hq diff a b (u _ (by simp))
  have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow l)
  subst r
  have t := u (q^b) (by simp)
  rw [mul_comm] at t
  exact lucas_unit hq hp diff.symm b a t

theorem power_interp (hp : p.Prime) (hq : q.Prime) (diff : p≠q) (a b : ℕ) :
    Interpolates (visible (p^a*q^b) {1,p^a,q^b}) (p^a*q^b-1) :=
  (last_iff (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) _).mpr
    (power_gcd hp hq diff a b)

theorem visible_bounds (bound : ∀ i ∈ H, 0 < i ∧ i < M) :
    ∃ h : (visible M H).Nonempty, (visible M H).min' h=0 ∧ (visible M H).max' h=M ∧
      #(visible M H)=M+1-#H := by
  have u : (0:ℤ) ∈ visible M H := by
    simpa using mem_visible (Nat.zero_le M) (show 0 ∉ H from fun t => lt_irrefl 0 (bound 0 t).1)
  have v := mem_visible (le_refl M) (show M ∉ H from fun t => lt_irrefl M (bound M t).2)
  have h : (visible M H).Nonempty := ⟨0,u⟩
  refine ⟨h,(min'_eq_iff _ h _).mpr ⟨u,?_⟩,(max'_eq_iff _ h _).mpr ⟨v,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact Nat.cast_nonneg i
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1)
  · have he : H ⊆ range (M+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_lt (bound i hi).2)
    rw [visible,card_image_of_injective _ Nat.cast_injective,card_sdiff_of_subset he,card_range]

end WordBases.Pieces.WindowPoly.Spare
