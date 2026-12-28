module
public import WordBases.TwinThree

/-! Two different admissible swaps of unequal weights give distinct
aligned solutions, in addition to the unswapped one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Runs Finset
variable {m n : ℕ} {c : Fin n → ℕ} {i j p q : Fin n}

def Cross (c : Fin n → ℕ) (i j : Fin n) := i<j ∧ j.val≤c i ∧ c i<c j

theorem cross_of_not_flat (a : Monotone c) (f : ¬Flat c) : ∃ i j, Cross c i j := by
  unfold Flat at f
  push Not at f
  obtain ⟨i,j,le,lo,ne⟩ := f
  have g := lt_of_le_of_ne (a le) (Ne.symm ne)
  exact ⟨i,j,lt_of_le_of_ne le (fun e => ne (congrArg c e.symm)),lo,g⟩

private theorem swap_ok (a : ∀ t, t.val≤c t ∧ c t<n)
    (h : Cross c i j) (t : Fin n) : t.val ≤ c (Equiv.swap i j t) := by
  by_cases u : t=i
  · rw [u,Equiv.swap_apply_left]
    exact (a i).1.trans h.2.2.le
  by_cases v : t=j
  · rw [v,Equiv.swap_apply_right]; exact h.2.1
  rw [Equiv.swap_apply_of_ne_of_ne u v]
  exact (a t).1

private theorem swap_recover (u : Cross c i j) (v : Cross c p q)
    (eq : ∀ t, c (Equiv.swap i j t) = c (Equiv.swap p q t)) : i=p ∧ j=q := by
  have e := eq i
  have f := eq j
  rw [Equiv.swap_apply_left] at e
  rw [Equiv.swap_apply_right] at f
  have a := u.2.2
  have b := v.2.2
  constructor
  · by_contra ne
    by_cases r : i=q
    · rw [r,Equiv.swap_apply_right] at e
      rw [r] at a
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ne r] at e
    omega
  · by_contra ne
    by_cases r : j=p
    · rw [r,Equiv.swap_apply_left] at f
      rw [r] at a
      omega
    rw [Equiv.swap_apply_of_ne_of_ne r ne] at f
    omega

private theorem other_unique {α : Type} {S : Set α} {x y z : α}
    (h : S.ncard=2) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (a : y≠x) (b : z≠x) : y=z := by
  obtain ⟨u,v,_,rfl⟩ := Set.ncard_eq_two.mp h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
  grind

private def assign (c : Fin n → ℕ) (b : ∀ t, c t<n) (σ : Equiv.Perm (Fin n)) :=
  codes (realize (allocation c σ b))

private theorem eqWeight (b : ∀ t, c t<n) (σ τ : Equiv.Perm (Fin n))
    (pσ : ∀ t, t.val≤c (σ t)) (pτ : ∀ t, t.val≤c (τ t))
    (e : assign c b σ=assign c b τ) (t : Fin n) : c (σ t)=c (τ t) := by
  have g := congrArg (fun z : Choices n => (z t).val) (realize_injective e)
  change c (σ t)-t.val=c (τ t)-t.val at g
  have := pσ t
  have := pτ t
  omega

private theorem changed (a : ∀ t, t.val≤c t ∧ c t<n) (h : Cross c i j) :
    assign c (fun t => (a t).2) (Equiv.swap i j)≠
      assign c (fun t => (a t).2) (Equiv.refl _) := by
  intro e
  have g := eqWeight _ _ _ (swap_ok a h) (fun t => (a t).1) e i
  rw [Equiv.swap_apply_left,Equiv.refl_apply] at g
  exact h.2.2.ne' g

theorem only_cross (a : ∀ t, t.val≤c t ∧ c t<n) (two : (single m c).ncard=2)
    (u : Cross c i j) (v : Cross c p q) : i=p ∧ j=q := by
  have b := fun t => (a t).2
  have two0 : (single 0 c).ncard=2 := by
    have lo := two_lower 0 a (fun f => u.2.2.ne' (f i j u.1.le u.2.1))
    have hi := zero_le_offset m b
    omega
  apply swap_recover u v
  apply eqWeight b _ _ (swap_ok a u) (swap_ok a v)
  exact other_unique two0 (allocation_mem c (Equiv.refl _) b (fun t => (a t).1))
    (allocation_mem c _ b (swap_ok a u)) (allocation_mem c _ b (swap_ok a v))
    (changed a u) (changed a v)

/-- Three sets leave room for no further assignment once two different
exchanges are known. -/
private theorem three_cover (a : ∀ t, t.val≤c t ∧ c t<n) (three : (single m c).ncard=3)
    (u : Cross c i j) (v : Cross c p q) (ne : ¬(i=p ∧ j=q))
    (σ : Equiv.Perm (Fin n)) (ok : ∀ t, t.val≤c (σ t)) :
    (∀ t, c (σ t)=c t) ∨ (∀ t, c (σ t)=c (Equiv.swap i j t)) ∨
      (∀ t, c (σ t)=c (Equiv.swap p q t)) := by
  let b := fun t => (a t).2
  let S := assign c b (Equiv.refl _)
  let U := assign c b (Equiv.swap i j)
  let V := assign c b (Equiv.swap p q)
  have xy : U≠V := fun g => ne (swap_recover u v
    (eqWeight b _ _ (swap_ok a u) (swap_ok a v) g))
  have card : ({S,U,V} : Set (Finset ℕ)).ncard=3 :=
    Set.ncard_eq_three.mpr ⟨S,U,V,(changed a u).symm,(changed a v).symm,xy,rfl⟩
  have idOk (t : Fin n) : t.val≤c (Equiv.refl _ t) := (a t).1
  have inc : ({S,U,V} : Set (Finset ℕ)) ⊆ single 0 c := by
    rintro _ (rfl|rfl|rfl)
    · exact allocation_mem c _ b idOk
    · exact allocation_mem c _ b (swap_ok a u)
    exact allocation_mem c _ b (swap_ok a v)
  have eq := Set.eq_of_subset_of_ncard_le inc (show (single 0 c).ncard≤({S,U,V} : Set (Finset ℕ)).ncard by
    rw [card,← three];exact zero_le_offset m b) (single_finite b 0)
  have mem : assign c b σ ∈ ({S,U,V} : Set (Finset ℕ)) := by
    rw [eq];exact allocation_mem c _ b ok
  rcases mem with e|e|e
  · exact .inl (eqWeight b _ _ ok idOk e)
  · exact .inr (.inl (eqWeight b _ _ ok (swap_ok a u) e))
  exact .inr (.inr (eqWeight b _ _ ok (swap_ok a v) e))

theorem only_two_cross (a : ∀ t, t.val≤c t ∧ c t<n) (three : (single m c).ncard=3)
    (u : Cross c i j) (v : Cross c p q) (ne : ¬(i=p ∧ j=q))
    {r s : Fin n} (w : Cross c r s) :
    (r=i ∧ s=j) ∨ (r=p ∧ s=q) := by
  rcases three_cover a three u v ne _ (swap_ok a w) with e|e|e
  · have g := e r
    rw [Equiv.swap_apply_left] at g
    exact (w.2.2.ne' g).elim
  · exact Or.inl (swap_recover w u e)
  exact Or.inr (swap_recover w v e)

theorem no_cross_chain (a : ∀ t, t.val≤c t ∧ c t<n) (three : (single m c).ncard=3)
    (u : Cross c i j) (v : Cross c j q) : False := by
  let σ := (Equiv.swap i j).trans (Equiv.swap j q)
  have ei : σ i=q := by simp [σ]
  have ej : σ j=i := by
    simp only [σ,Equiv.trans_apply,Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne u.1.ne (u.1.trans v.1).ne
  have eq : σ q=j := by
    simp only [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (u.1.trans v.1).ne' v.1.ne',
      Equiv.swap_apply_right]
  have h (t : Fin n) : t.val≤c (σ t) := by
    by_cases ti : t=i
    · rw [ti,ei];exact (a i).1.trans (u.2.2.trans v.2.2).le
    by_cases tj : t=j
    · rw [tj,ej];exact u.2.1
    by_cases tq : t=q
    · rw [tq,eq];exact v.2.1
    rw [show σ t=t by simp only [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ti tj,
      Equiv.swap_apply_of_ne_of_ne tj tq]]
    exact (a t).1
  rcases three_cover a three u v (fun e => u.1.ne e.1) σ h with t|t|t
  · exact (u.2.2.trans v.2.2).ne' (ei ▸ t i)
  · have g := t i
    rw [ei,Equiv.swap_apply_left] at g
    exact v.2.2.ne' g
  have g := t j
  rw [ej,Equiv.swap_apply_left] at g
  exact (u.2.2.trans v.2.2).ne g

end WordBases.Pieces.WindowPoly
