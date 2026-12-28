module
public import WordBases.SlotLower

/-! Rotate a block of light rows and exchange its first slot with one
of the available heavy slots. This realizes the degree of the common
factorial quotient as a lower bound on the number of extra solutions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Runs Finset
variable {m n q t : ℕ} {c : Fin n → ℕ}

private def rotateVal (q i j x : ℕ) :=
  if x=i then j else if x=j then q-1 else if i<x ∧ x<q then x-1 else x

private theorem rotate_lt {i j x : ℕ} (a : i<q) (b : q≤j) (d : j<n) (e : x<n) :
    rotateVal q i j x < n := by
  unfold rotateVal
  split_ifs <;> omega

private theorem rotate_inj {i j x y : ℕ} (a : i<q) (b : q≤j)
    (e : rotateVal q i j x = rotateVal q i j y) : x=y := by
  unfold rotateVal at e
  split_ifs at e <;> omega

private noncomputable def turn (size : q+t≤n) (p : Fin q × Fin t) : Equiv.Perm (Fin n) :=
  let f (x : Fin n) : Fin n := ⟨rotateVal q p.1.val (q+p.2.val) x.val,
    rotate_lt p.1.isLt (by omega) (by omega) x.isLt⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro x y e
    exact Fin.ext (rotate_inj p.1.isLt (show q≤q+p.2.val by omega) (congrArg Fin.val e))))

private theorem turn_val (size : q+t≤n) (p : Fin q × Fin t) (x : Fin n) :
    (turn size p x).val=rotateVal q p.1.val (q+p.2.val) x.val := rfl

private theorem turn_valid (size : q+t≤n) (a : c ∈ Profiles.allowed n)
    (whole : Whole c) (last : ∀ x : Fin n, x.val+1=q → c x+1=q+t)
    (p : Fin q × Fin t) (x : Fin n) : x.val ≤ c (turn size p x) := by
  have h := turn_val size p x
  have u := a.2 (turn size p x)
  unfold rotateVal at h
  split_ifs at h
  · omega
  · have := last (turn size p x) (by omega)
    omega
  · have := whole (turn size p x) (by omega)
    omega
  omega

private theorem turn_light (size : q+t≤n) (p : Fin q × Fin t) (x : Fin n) :
    (turn size p x).val<q ↔ (x.val<q ∧ x.val≠p.1.val) ∨ x.val=q+p.2.val := by
  rw [turn_val,rotateVal]
  split_ifs <;> omega

/-- A whole piece with q nonmaximum rows ending at height q+t-1
has at least 1+q*t solutions at every offset. -/
theorem degree_lower (m : ℕ) (size : q+t≤n) (a : c ∈ Profiles.allowed n)
    (whole : Whole c) (last : ∀ x : Fin n, x.val+1=q → c x+1=q+t)
    (cut : ∀ x, c x+1<n ↔ x.val<q) :
    q*t+1 ≤ (single m c).ncard := by
  let σ : Option (Fin q × Fin t) → Equiv.Perm (Fin n) :=
    fun z => z.elim (Equiv.refl _) (turn size)
  have ok (z : Option (Fin q × Fin t)) (x : Fin n) : x.val ≤ c (σ z x) := by
    cases z with
    | none => exact (a.2 x).1
    | some p => exact turn_valid size a whole last p x
  have b := fun x => (a.2 x).2
  let g := fun z => codes (realize (allocation c (σ z) b))
  have inj : Function.Injective g := by
    intro u v e
    have same (x : Fin n) : (σ u x).val<q ↔ (σ v x).val<q := by
      have h := congrArg (fun y : Choices n => (y x).val) (realize_injective e)
      change c (σ u x)-x.val = c (σ v x)-x.val at h
      have e₀ := ok u x
      have e₁ := ok v x
      rw [← cut,← cut]
      omega
    cases u <;> cases v
    · rfl
    · rename_i p
      let x : Fin n := ⟨p.1.val,by omega⟩
      have f := (turn_light size p x).mp ((same x).mp p.1.isLt)
      have : x.val=p.1.val := rfl
      omega
    · rename_i p
      let x : Fin n := ⟨p.1.val,by omega⟩
      have f := (turn_light size p x).mp ((same x).mpr p.1.isLt)
      have : x.val=p.1.val := rfl
      omega
    · rename_i p z
      have both (x : Fin n) := ((turn_light size p x).symm.trans (same x)).trans
        (turn_light size z x)
      apply congrArg some
      apply Prod.ext
      · exact Fin.ext (by have h := both ⟨p.1.val,by omega⟩;simp only at h;omega)
      · rcases (both ⟨q+p.2.val,by omega⟩).mp (.inr rfl) with h|h
        · exact (not_lt_of_ge (Nat.le_add_right q p.2.val) h.1).elim
        exact Fin.ext (Nat.add_left_cancel (show q+p.2.val=q+z.2.val from h))
  have sub : g '' Set.univ ⊆ single 0 c := by
    rintro _ ⟨x,_,rfl⟩
    exact allocation_mem c _ b (ok x)
  have bd := Set.ncard_le_ncard sub (single_finite b 0)
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bd
  exact bd.trans (zero_le_offset m b)

end WordBases.Pieces.WindowPoly
