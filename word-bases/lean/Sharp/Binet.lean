module

public import Sharp.Cost
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort

/-! A weighted Cauchy--Binet identity over the integers.
Group the column expansion by the image of the indexing function. -/
@[expose] public section

namespace Sharp
open Finset Matrix SequenceProofs SequenceProofs.Mirror

variable {k : ℕ}

/-- Columns are indexed by natural numbers. Only finitely many enter a Gram sum. -/
abbrev Family (k : ℕ) := Fin k → ℕ → ℤ

def sub (A : Family k) (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun a i => A a (f i)

def gram (A : Family k) (s : Finset ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun a b => ∑ i ∈ s, A a i * ((scale i : ℤ) * A b i)

def mass (A : Family k) (s : Finset ℕ) : ℤ := (gram A s).det

def weight (s : Finset ℕ) : ℤ := ∏ i ∈ s, (scale i : ℤ)

private def summand (A : Family k) (f : Fin k → ℕ) : ℤ :=
  (sub A f).det * ∏ i, ((scale (f i) : ℤ) * A i (f i))

theorem sub_inj {A : Family k} {f : Fin k → ℕ} (h : (sub A f).det ≠ 0) :
    Function.Injective f := by
  intro i j he
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (by intro a; simp [sub, he]))

private theorem expand_mass (A : Family k) (s : Finset ℕ) :
    mass A s = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => s), summand A f := by
  unfold mass gram
  simp only [Matrix.det_apply', of_apply, prod_univ_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [summand, sub, Matrix.det_apply', of_apply, prod_mul_distrib, sum_mul, mul_assoc]

private theorem summand_size {A : Family k} {f : Fin k → ℕ} (h : summand A f ≠ 0) :
    (univ.image f).card = k := by
  have hd : (sub A f).det ≠ 0 := by
    intro he
    apply h
    rw [summand, he, zero_mul]
  rw [card_image_of_injective _ (sub_inj hd), card_univ, Fintype.card_fin]

private theorem restrict_mass {A : Family k} {s t : Finset ℕ} (ht : t ∈ powersetCard k s) :
    mass A t = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => s),
      if univ.image f = t then summand A f else 0 := by
  obtain ⟨hst, hc⟩ := mem_powersetCard.mp ht
  rw [expand_mass]
  let F := fun f : Fin k → ℕ => if univ.image f = t then summand A f else 0
  calc
    _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => t), F f := by
      apply sum_congr rfl
      intro f hf
      by_cases hz : summand A f = 0
      · simp [F, hz]
      have hi : univ.image f ⊆ t := image_subset_iff.mpr
        fun i _ => Fintype.mem_piFinset.mp hf i
      have he := eq_of_subset_of_card_le hi (by rw [hc, summand_size hz])
      simp [F, he]
    _ = _ := by
      apply sum_subset (s₁:=Fintype.piFinset (fun _ : Fin k => t))
      · intro f hf
        exact Fintype.mem_piFinset.mpr fun i => hst (Fintype.mem_piFinset.mp hf i)
      · intro f _ hf
        have hn : univ.image f ≠ t := by
          intro he
          apply hf
          exact Fintype.mem_piFinset.mpr fun i => he ▸ mem_image_of_mem f (mem_univ i)
        simp [F, hn]

theorem binet (A : Family k) (s : Finset ℕ) :
    mass A s = ∑ t ∈ powersetCard k s, mass A t := by
  rw [sum_congr rfl (fun t ht => restrict_mass (A:=A) (s:=s) ht), sum_comm, expand_mass]
  apply sum_congr rfl
  intro f hf
  rw [sum_ite_eq]
  by_cases hz : summand A f = 0
  · simp [hz]
  have hi : univ.image f ⊆ s := image_subset_iff.mpr
    fun i _ => Fintype.mem_piFinset.mp hf i
  rw [ite_eq_left (mem_powersetCard.mpr ⟨hi, summand_size hz⟩)]

theorem square_mass (A : Family k) {f : Fin k → ℕ} (hf : Function.Injective f) :
    mass A (univ.image f) = weight (univ.image f) * (sub A f).det ^ 2 := by
  let M := sub A f
  have he : gram A (univ.image f) =
      M * Matrix.of (fun i j => (scale (f i) : ℤ)* Mᵀ i j) := by
    ext a b
    simp only [gram, of_apply, Matrix.mul_apply, transpose_apply, M, sub]
    rw [sum_image hf.injOn]
  rw [mass, he, det_mul, det_mul_column, det_transpose, weight, prod_image hf.injOn]
  unfold M
  ring

theorem mass_cols (A : Family k) (s : Finset ℕ) (h : s.card = k) :
    mass A s = weight s * (sub A (s.orderEmbOfFin h)).det ^ 2 := by
  have he := square_mass A (s.orderEmbOfFin h).injective
  rw [image_orderEmbOfFin_univ] at he
  exact he

theorem weight_pos (s : Finset ℕ) : 0 < weight s :=
  prod_pos fun i _ => Int.natCast_pos.mpr (scale_pos i)

theorem mass_nonneg (A : Family k) (s : Finset ℕ) : 0 ≤ mass A s := by
  rw [binet]
  refine sum_nonneg fun t ht => ?_
  rw [mass_cols A t (mem_powersetCard.mp ht).2]
  exact mul_nonneg (weight_pos _).le (sq_nonneg _)

theorem full_rank {A : Family k} {s : Finset ℕ} (h : 0 < mass A s) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ s) ∧ (sub A f).det ≠ 0 := by
  by_contra! hz
  have he : mass A s = 0 := by
    rw [expand_mass]
    apply sum_eq_zero
    intro f hf
    rw [summand, hz f (Fintype.mem_piFinset.mp hf), zero_mul]
  exact h.ne' he

end Sharp
