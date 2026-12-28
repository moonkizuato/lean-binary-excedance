module
public import WordBases.SlotLower

/-! Every weight below the maximum in a whole piece is strictly smaller
than its number of solutions. This bounds the light prefix without any
assumption on the number of heavy rows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Runs Finset
variable {m n r : ℕ} {c : Fin n → ℕ} {i j : Fin n}

private theorem up_at (h : Cross c i j) (t : Fin n) :
    c t < c (Equiv.swap i j t) ↔ t = i := by
  by_cases u : t=i
  · simp [u,h.2.2]
  by_cases v : t=j
  · rw [v,Equiv.swap_apply_right]
    exact iff_of_false (not_lt_of_ge h.2.2.le) (by omega)
  rw [Equiv.swap_apply_of_ne_of_ne u v]
  simp [u]

private theorem down_at (h : Cross c i j) (t : Fin n) :
    c (Equiv.swap i j t) < c t ↔ t = j := by
  by_cases v : t=j
  · simp [v,h.2.2]
  by_cases u : t=i
  · rw [u,Equiv.swap_apply_left]
    exact iff_of_false (not_lt_of_ge h.2.2.le) (by omega)
  rw [Equiv.swap_apply_of_ne_of_ne u v]
  simp [v]

theorem cross_lower (m : ℕ) (a : ∀ t, t.val≤c t ∧ c t<n)
    (f : Fin r → Fin n × Fin n) (hf : Function.Injective f)
    (valid : ∀ t, Cross c (f t).1 (f t).2) : r+1 ≤ (single m c).ncard := by
  have b := fun t => (a t).2
  let σ : Option (Fin r) → Equiv.Perm (Fin n) :=
    fun z => z.elim (Equiv.refl _) (fun t => Equiv.swap (f t).1 (f t).2)
  have ok (u : Option (Fin r)) (t : Fin n) : t.val ≤ c (σ u t) := by
    cases u with
    | none => exact (a t).1
    | some z =>
      change t.val ≤ c (Equiv.swap (f z).1 (f z).2 t)
      by_cases x : t=(f z).1
      · rw [x,Equiv.swap_apply_left]
        exact (a _).1.trans (valid z).2.2.le
      by_cases y : t=(f z).2
      · rw [y,Equiv.swap_apply_right]
        exact (valid z).2.1
      rw [Equiv.swap_apply_of_ne_of_ne x y]
      exact (a t).1
  let g := fun u => codes (realize (allocation c (σ u) b))
  have h : Function.Injective g := by
    intro u v e
    have same (t : Fin n) : c (σ u t) = c (σ v t) := by
      have x := congrArg (fun z : Choices n => (z t).val) (realize_injective e)
      change c (σ u t)-t.val = c (σ v t)-t.val at x
      have := ok u t
      have := ok v t
      omega
    cases u <;> cases v
    · rfl
    · rename_i v
      have w := (up_at (valid v) _).mpr rfl
      change c (f v).1 < c (σ (some v) (f v).1) at w
      rw [← same] at w
      exact (lt_irrefl _ w).elim
    · rename_i u
      have w := (up_at (valid u) _).mpr rfl
      change c (f u).1 < c (σ (some u) (f u).1) at w
      rw [same] at w
      exact (lt_irrefl _ w).elim
    · rename_i u v
      apply congrArg some
      apply hf
      apply Prod.ext
      · apply (up_at (valid v) _).mp
        change c (f u).1 < c (σ (some v) (f u).1)
        rw [← same]
        exact (up_at (valid u) _).mpr rfl
      · apply (down_at (valid v) _).mp
        change c (σ (some v) (f u).2) < c (f u).2
        rw [← same]
        exact (down_at (valid u) _).mpr rfl
  have sub : g '' Set.univ ⊆ single 0 c := by
    rintro _ ⟨x,_,rfl⟩
    exact allocation_mem c _ b (ok x)
  have bound := Set.ncard_le_ncard sub (single_finite b 0)
  rw [Set.ncard_image_of_injective _ h,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_option,Fintype.card_fin] at bound
  exact bound.trans (zero_le_offset m b)

/-- At most K solutions force every nonmaximum entry of a whole piece
to be at most K-1. The argument uses only a single swap at a time. -/
theorem light_bound (m : ℕ) (a : c ∈ Profiles.allowed n) (g : Whole c)
    (i : Fin n) (lo : c i+1 < n) : c i < (single m c).ncard := by
  let t (j : Fin (c i)) : Fin n := ⟨j.val,by omega⟩
  let z (j : Fin (c i)) : Fin n := ⟨c (t j),(a.2 _).2⟩
  let f (j : Fin (c i)) :=
    if c (t j) ≤ c i then (t j,z j) else (i,t j)
  have inj : Function.Injective f := by
    intro j k eq
    unfold f at eq
    have jt : (t j).val=j.val := rfl
    have kt : (t k).val=k.val := rfl
    have jz : (z j).val=c (t j) := rfl
    have kz : (z k).val=c (t k) := rfl
    split_ifs at eq <;> rw [Prod.mk.injEq] at eq
    · exact Fin.ext (congrArg (fun w : Fin n => w.val) eq.1)
    · rw [eq.1] at jz
      rw [eq.2] at jz
      omega
    · rw [← eq.1] at kz
      rw [← eq.2] at kz
      omega
    exact Fin.ext (congrArg (fun w : Fin n => w.val) eq.2)
  have ok (j : Fin (c i)) : Cross c (f j).1 (f j).2 := by
    unfold f
    split
    · exact endpoint_cross g a.2 (t j) (by omega)
    · rename_i ne
      exact ⟨lt_of_not_ge (fun h => ne (a.1 h)),j.isLt.le,lt_of_not_ge ne⟩
  exact cross_lower m a.2 f inj ok

theorem past_prefix (m K : ℕ) (a : c ∈ Profiles.allowed n) (g : Whole c)
    (few : (single m c).ncard ≤ K) (i : Fin n) (late : K ≤ i.val+1) : c i+1=n := by
  have b := a.2 i
  by_contra ne
  have h := light_bound m a g i (by omega)
  have e := g i (by omega)
  omega

end WordBases.Pieces.WindowPoly
