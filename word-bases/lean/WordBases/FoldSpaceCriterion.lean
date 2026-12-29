module
public import WordBases.FoldSpaceWitness

/-! Exact characterization of all exponential upper bounds on the masses of sum fibers, even when a constant prefactor is allowed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K}

def Tests (z B : K) : Prop :=
  ∀ k : ℕ, 0 < k → (k:K)*z^2*B^k+2*z^2 ≤ (B^k)^2

def Dominates (z B : K) : Prop :=
  ∃ M : K, ∀ v : List ℕ, mass z v ≤ M*B^v.length

theorem tests_strict (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (hz : 0<z) (hb : 0<B) (t : Tests z B) : 1<B := by
  by_contra! low
  obtain ⟨k,hk⟩ := arch (1/z^2)
  have pos := pow_pos hz 2
  have v := (div_lt_iff₀ pos).mp hk
  have p : 0<k := by
    by_contra! bot
    have : k=0 := by omega
    simp [this] at v
    exact zero_le_one.not_gt v
  have q : B^k < (k:K)*z^2 := lt_of_le_of_lt (pow_le_one₀ hb.le low) v
  nlinarith only [mul_lt_mul_of_pos_right q (pow_pos hb k), t k p, pos]

theorem exact_bound (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (hz : 0<z) (hb : 0<B) : Dominates z B ↔ Tests z B := by
  constructor
  · rintro ⟨M,h⟩ k hk
    by_contra! bad
    obtain ⟨m,hm⟩ := violation arch hb hz hk bad M
    exact (h _).not_gt hm
  intro t
  refine ⟨1,fun v => ?_⟩
  rw [one_mul]
  exact upper ⟨hz,(tests_strict arch hz hb t).le,t⟩ v

theorem exact_fiber (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (hz : 0<z) (hb : 0<B) :
    (∀ v : List ℕ, (∑ p ∈ Moment.fiber v, z^(p.1.length+p.2.length)) ≤ B^v.length) ↔
      ∀ k : ℕ, 0<k → (k:K)*z^2*B^k+2*z^2 ≤ (B^k)^2 := by
  constructor
  · intro h
    exact (exact_bound arch hz hb).mp ⟨1,fun v => by rw [one_mul];exact h v⟩
  intro h
  exact upper_fiber ⟨hz,(tests_strict arch hz hb h).le,h⟩

theorem prefactor (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (hz : 0<z) (hb : 0<B) (h : Dominates z B) (v : List ℕ) :
    mass z v ≤ B^v.length :=
  (exact_fiber arch hz hb).mpr ((exact_bound arch hz hb).mp h) v

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
