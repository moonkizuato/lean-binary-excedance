module
public import WordBases.SpareMinor

/-! In each permutation term at most one column meets the unrestricted
row. Assign each adjacent gcd to its endpoint away from that column. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {t : Fin (s+1) → ℕ}

theorem link_side (M : ℕ) (x : Fin (s+1) → ℕ) (r : Fin (s+1)) (i : Fin s) :
    link M (x i.castSucc) (x i.succ) ∣ M.choose (x (r.succAbove i)) := by
  rcases lt_or_ge i.castSucc r with h|h
  · rw [Fin.succAbove_of_castSucc_lt r i h]
    exact Nat.gcd_dvd_left _ _
  rw [Fin.succAbove_of_le_castSucc r i h]
  exact Nat.gcd_dvd_right _ _

theorem chain_dvd {B : Matrix (Fin M) (Fin M) ℤ} (x : Fin (s+1) → ℕ)
    (c : Fin (s+1) → Fin M) (inj : Function.Injective c) (free : Fin M)
    (h : ∀ i j, j≠free → (M.choose (x i):ℤ) ∣ B j (c i)) :
    (cost M x:ℤ) ∣ B.det := by
  rw [det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have a : ∃ r : Fin (s+1), ∀ j, j≠r → σ (c j)≠free := by
    by_cases hit : ∃ r, σ (c r)=free
    · obtain ⟨r,e⟩ := hit
      exact ⟨r,fun j ne eq => ne (inj (σ.injective (eq.trans e.symm)))⟩
    exact ⟨0,fun j _ e => hit ⟨j,e⟩⟩
  obtain ⟨r,off⟩ := a
  let f := c ∘ r.succAbove
  have fi : Function.Injective f := inj.comp Fin.succAbove_right_injective
  apply dvd_trans _ (prod_dvd_prod_of_subset (univ.image f) univ
    (fun j => B (σ j) j) (subset_univ _))
  rw [prod_image fi.injOn,cost,Nat.cast_prod]
  apply prod_dvd_prod_of_dvd
  intro i _
  have d := link_side M x r i
  exact dvd_trans (Int.natCast_dvd_natCast.mpr d) (h (r.succAbove i) _ (off _ (Fin.succAbove_ne _ _)))

variable {y : Fin n → ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem Holes.divides (g : Holes (n+1+s) y t) (h : Rows A y)
    (hi : ∀ i, y i ∈ Icc 1 (n+1+s)) (unit : A.det.natAbs=1) :
    cost (n+1+s) (fold (n+1+s) ∘ t) ∣ scale (n+1+s) s := by
  let c (i : Fin (s+1)) : Fin (n+1+s) :=
    ⟨t i-1,by have := mem_Icc.mp (g.where_at i).1;omega⟩
  have lab (i) : label (c i)=t i := by
    have := mem_Icc.mp (g.where_at i).1
    dsimp [c,label]
    omega
  have inj : Function.Injective c := by
    intro i j eq
    exact g.inj (by rw [← lab,← lab j,eq])
  have a := chain_dvd (B:=scaled s A y) (fold (n+1+s) ∘ t) c inj
    ((0 : Fin (n+1)).castAdd s)
  rw [← scaled_abs unit y s]
  suffices (↑(cost (n+1+s) (fold (n+1+s) ∘ t)):ℤ) ∣ (scaled s A y).det by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr this
  apply a
  intro i j ne
  have off (r) : y r≠label (c i) := by
    rw [lab]
    exact fun e => (g.where_at i).2 (mem_image.mpr ⟨r,mem_univ _,e⟩)
  have b := h.factor s hi (c i) off j ne
  rw [lab] at b
  simp only [Function.comp_apply,fold]
  rcases le_total (t i) (n+1+s-t i) with e|e
  · rw [min_eq_left e];exact b
  rw [min_eq_right e,Nat.choose_symm (mem_Icc.mp (g.where_at i).1).2]
  exact b

end WordBases.Pieces.WindowPoly.Spare
