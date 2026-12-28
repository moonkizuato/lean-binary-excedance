module
public import WordBases.SparePowers

/-! On intervals with the three indicated holes the minimal degree is
one greater than the cardinality and one less than the diameter. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Polynomial
variable {M D i j p q a b : ℕ} {H : Finset ℕ}

theorem power_sharp (hp : p.Prime) (hq : q.Prime) (diff : p≠q)
    (ha : 0<a) (hb : 0<b) :
    let S := visible (p^a*q^b) {1,p^a,q^b}
    ∃ h : S.Nonempty, #S+2=p^a*q^b ∧ S.max' h-S.min' h=(#S:ℤ)+2 ∧
      ∀ D, Interpolates S D ↔ #S+1≤D := by
  let H : Finset ℕ := {1,p^a,q^b}
  let M := p^a*q^b
  let S := visible M H
  have u : 1<p^a := Nat.one_lt_pow ha.ne' hp.one_lt
  have v : 1<q^b := Nat.one_lt_pow hb.ne' hq.one_lt
  have d : p^a≠q^b := by
    intro e
    have r : p ∣ q^b := e ▸ (dvd_pow_self p ha.ne')
    exact diff ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow r))
  have card : #H=3 := by simp [H,u.ne,v.ne,d]
  have left : p^a<M := by unfold M; nlinarith
  have right : q^b<M := by unfold M; nlinarith
  have bd (t) (ht : t ∈ H) : 0<t ∧ t<M := by
    simp only [H,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> omega
  obtain ⟨h,low,high,s⟩ := visible_bounds bd
  rw [card] at s
  have num : #S+2=M := by unfold S;omega
  have dist : S.max' h-S.min' h=(#S:ℤ)+2 := by
    unfold S
    rw [low,high,sub_zero]
    exact_mod_cast num.symm
  refine ⟨h,num,dist,?_⟩
  intro D
  change Interpolates S D ↔ #S+1≤D
  constructor
  · intro e
    by_contra! bad
    have := (degree_iff S h (D:=D) (by omega)).mp e
    omega
  intro le
  have ok : Interpolates S (M-1) := power_interp hp hq diff a b
  exact ok.weaken (Subset.refl S) (by omega)

theorem unbounded (B : ℕ) :
    ∃ S : Finset ℤ, ∃ h : S.Nonempty, B < #S ∧ S.max' h-S.min' h=(#S:ℤ)+2 ∧
      ∀ D, Interpolates S D ↔ #S+1≤D := by
  obtain ⟨h,size,dist,cut⟩ := power_sharp Nat.prime_two Nat.prime_three (by decide)
    (a:=B+1) (b:=1) (by omega) (by omega)
  refine ⟨_,h,?_,dist,cut⟩
  have : B+1 < 2^(B+1) := Nat.lt_two_pow_self
  conv_rhs at size => rw [pow_one]
  omega

end WordBases.Pieces.WindowPoly.Spare
