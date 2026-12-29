module
public import WordBases.FoldSpacePivot
public import WordBases.FoldSpaceAllLengths

/-! A uniform two-sided bound and uniqueness of its base. The lower side is witnessed at every length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

structure Optimal (z B : K) : Prop where
  upper : ∀ v : List ℕ, mass z v ≤ B^v.length
  lower : Attains z B

theorem pivot_bound (hz : 0<z) (hb : 1<B) (h : Pivot B k) (r : 0 ≤ residue z B k)
    (v : List ℕ) : mass z v ≤ B^v.length :=
  upper ⟨hz,hb.le,(single_test hb h).mpr r⟩ v

theorem pivot_optimal (hz : 0<z) (hb : 1<B) (h : Pivot B k) (r : residue z B k=0) :
    Optimal z B :=
  ⟨pivot_bound hz hb h r.ge,attain hz (zero_lt_one.trans hb) h.pos (sub_nonpos.mp r.le)⟩

theorem compare_rates (arch : ∀ x : K, ∃ n : ℕ, x<n) {C : K}
    (hc : 0<C) (a : Attains z B) (b : Dominates z C) : B≤C := by
  by_contra! h
  obtain ⟨c,cp,q⟩ := a
  obtain ⟨M,t⟩ := b
  have d : 1<B/C := (lt_div_iff₀ hc).mpr (by rwa [one_mul])
  obtain ⟨n,g⟩ := unbounded arch d (M/c)
  obtain ⟨v,e,r⟩ := q n
  have up := t v
  rw [e] at up
  rw [div_pow,div_lt_div_iff₀ cp (pow_pos hc _)] at g
  rw [mul_comm (B^n)] at g
  exact g.not_ge (r.trans up)

theorem optimal_unique (arch : ∀ x : K, ∃ n : ℕ, x<n) {C : K}
    (hb : 0<B) (hc : 0<C) (h : Optimal z B) (g : Optimal z C) : B=C := by
  exact le_antisymm (compare_rates arch hc h.lower ⟨1,fun v => by rw [one_mul];exact g.upper v⟩)
    (compare_rates arch hb g.lower ⟨1,fun v => by rw [one_mul];exact h.upper v⟩)

theorem Optimal.eventually (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (h : Optimal z B) {C : K} (hc : 0<C) (low : C<B) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∃ v : List ℕ, v.length=n ∧ C^n < mass z v := by
  obtain ⟨c,cp,q⟩ := h.lower
  have d : 1<B/C := (lt_div_iff₀ hc).mpr (by rwa [one_mul])
  obtain ⟨N,g⟩ := unbounded arch d (1/c)
  refine ⟨N,fun n e => ?_⟩
  obtain ⟨v,len,hv⟩ := q n
  have r := g.trans_le (pow_le_pow_right₀ d.le e)
  rw [div_pow,div_lt_div_iff₀ cp (pow_pos hc _),one_mul,mul_comm (B^n)] at r
  exact ⟨v,len,r.trans_le hv⟩

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
