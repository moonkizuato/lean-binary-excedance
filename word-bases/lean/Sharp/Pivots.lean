module

public import Sharp.Binet
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Choosing a basis of columns and locating its last pivot by Cramer's rule. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

variable {k r : ℕ}

theorem scale_dvd {i j : ℕ} (h : i ≤ j) : scale i ∣ scale j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [scale_step]
    exact dvd_mul_of_dvd_right ih _

theorem weight_dvd (s : Finset ℕ) : (D s.card : ℤ) ∣ weight s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm := max'_mem s h
      have he : s.erase m ⊆ range m := by
        intro i hi
        obtain ⟨hne, hin⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hin) hne)
      have hi := card_le_card he
      rw [card_range] at hi
      have hcard : s.card = (s.erase m).card+1 := (card_erase_add_one hm).symm
      rw [hcard, D_succ, Nat.cast_mul, weight, ← prod_erase_mul _ _ hm]
      exact mul_dvd_mul (ih _ (erase_ssubset hm)) (by exact_mod_cast scale_dvd hi)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [D, weight]

theorem weight_ge {s : Finset ℕ} (hs : s.card = k) : (D k : ℤ) ≤ weight s := by
  subst k
  exact Int.le_of_dvd (weight_pos s) (weight_dvd s)

theorem divisor (A : Family k) (s : Finset ℕ) : (D k : ℤ) ∣ mass A s := by
  rw [binet]
  apply dvd_sum
  intro t ht
  have hc := (mem_powersetCard.mp ht).2
  rw [mass_cols A t hc]
  exact dvd_mul_of_dvd_left (by rw [← hc]; exact weight_dvd t) _

def change (f : Fin k → ℕ) (p : Fin k) (i : ℕ) : Fin k → ℕ :=
  Function.update f p i

@[simp] theorem change_self (f : Fin k → ℕ) (p : Fin k) (i : ℕ) : change f p i p = i :=
  Function.update_self _ _ _

theorem change_ne {p q : Fin k} (hpq : p ≠ q) (f : Fin k → ℕ) (i : ℕ) :
    change f q i p = f p := Function.update_of_ne hpq _ _

theorem change_le {f : Fin k → ℕ} (hf : ∀ p, f p ≤ r) (p : Fin k) {i : ℕ} (hi : i ≤ r) :
    ∀ q, change f p i q ≤ r := by
  intro q
  by_cases h : q = p
  · subst q; rwa [change_self]
  · rw [change_ne h]
    exact hf q

theorem sub_change (A : Family k) (f : Fin k → ℕ) (p : Fin k) (i : ℕ) :
    sub A (change f p i) = (sub A f).updateCol p (fun a => A a i) := by
  ext a b
  by_cases h : b = p
  · subst b
    simp [sub]
  · simp [sub, change_ne h, Matrix.updateCol_ne h]

theorem exchange (A : Family k) (f : Fin k → ℕ) (i : ℕ) (a : Fin k) :
    (sub A f).det * A a i =
      ∑ p, A a (f p) * (sub A (change f p i)).det := by
  have h := congrFun (Matrix.mulVec_cramer (sub A f) (fun b => A b i)) a
  simp_rw [sub_change]
  simpa only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul,
    sub, of_apply] using h.symm

theorem basis_top {A : Family k} {a : Fin k} (ht : 0 < A a r)
    (h : 0 < mass A (range (r+1))) :
    ∃ (f : Fin k → ℕ) (q : Fin k), (∀ p, f p ≤ r) ∧ f q = r ∧ (sub A f).det ≠ 0 := by
  obtain ⟨f,hf,hd⟩ := full_rank h
  have hu : ∀ p, f p ≤ r := fun p => mem_range_succ_iff.mp (hf p)
  by_contra! hn
  apply mul_ne_zero hd ht.ne'
  rw [exchange]
  apply sum_eq_zero
  intro p _
  rw [hn (change f p r) p (change_le hu p le_rfl) (change_self _ _ _), mul_zero]

/-- A basis containing column r, chosen with maximal second-largest index j. -/
structure Pivot (A : Family k) (r j : ℕ) (f : Fin k → ℕ) (q : Fin k) : Prop where
  le : ∀ p, f p ≤ r
  top : f q = r
  nz : (sub A f).det ≠ 0
  below : j < r
  hit : ∃ p, p ≠ q ∧ f p = j
  max : ∀ (g : Fin k → ℕ) (p t : Fin k), (∀ b, g b ≤ r) → g t = r →
    (sub A g).det ≠ 0 → p ≠ t → g p ≤ j

theorem pivot_exists {A : Family (k+2)} {a : Fin (k+2)} (ht : 0 < A a r)
    (h : 0 < mass A (range (r+1))) :
    ∃ j f q, Pivot A r j f q := by
  classical
  let candidates := (range r).filter fun i => ∃ (f : Fin (k+2) → ℕ) (q p : Fin (k+2)),
    (∀ b, f b ≤ r) ∧ f q = r ∧ (sub A f).det ≠ 0 ∧ p ≠ q ∧ f p = i
  have mem (f : Fin (k+2) → ℕ) (q p : Fin (k+2)) (hu : ∀ b, f b ≤ r)
      (hq : f q = r) (hd : (sub A f).det ≠ 0) (hp : p ≠ q) : f p ∈ candidates := by
    have hlt : f p < r := lt_of_le_of_ne (hu p) (fun e => hp (sub_inj hd (e.trans hq.symm)))
    exact mem_filter.mpr ⟨mem_range.mpr hlt, f,q,p,hu,hq,hd,hp,rfl⟩
  have ne : candidates.Nonempty := by
    obtain ⟨f,q,hu,hq,hd⟩ := basis_top ht h
    obtain ⟨p,hp⟩ := exists_ne q
    exact ⟨f p, mem f q p hu hq hd hp⟩
  obtain ⟨hj,f,q,p,hu,hq,hd,hp,he⟩ := mem_filter.mp (max'_mem candidates ne)
  exact ⟨_,f,q,hu,hq,hd,mem_range.mp hj,⟨p,hp,he⟩,
    fun g b t hb hg hn hbt => le_max' _ _ (mem g t b hb hg hn hbt)⟩

variable {A : Family k} {j : ℕ} {f : Fin k → ℕ} {q : Fin k}

theorem Pivot.tail_relation (P : Pivot A r j f q) {i : ℕ} (hi : j < i) (hir : i ≤ r)
    (a : Fin k) :
    (sub A f).det * A a i = A a r * (sub A (change f q i)).det := by
  rw [exchange, sum_eq_single q]
  · rw [P.top]
  · intro b _ hb
    have hz : (sub A (change f b i)).det = 0 := by
      by_contra hn
      have h := P.max (change f b i) b q (change_le P.le b hir)
        ((change_ne hb.symm f i).trans P.top) hn hb
      rw [change_self] at h
      exact hi.not_ge h
    rw [hz, mul_zero]
  · simp

end Sharp
