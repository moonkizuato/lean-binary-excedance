module
public import WordBases.FoldQuartetHalf

/-! The normalized mass is a product contribution, two mixed sums and one inner product. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def singlesLeft (z : ℝ) (l i j a s : ℕ) :=
  ∑ q ∈ valid s j, single z l a (edge i) q

def singlesRight (z : ℝ) (k i j m c s : ℕ) :=
  ∑ q ∈ SparseEnds.cut s i, single z k c (rev j m) q

def singlesBoth (z : ℝ) (l k i j m a s c : ℕ) :=
  ∑ q ∈ antidiagonal s, single z l a (edge i) q * single z k c (rev j m) q

theorem product_eq (z : ℝ) (l k i j m a s c : ℕ) :
    product z l k i j m a s c =
      entry z l i a * entry z k m c * ((#(Correction.core s i j):ℝ)*z^2) +
      z * entry z k m c * singlesLeft z l i j a s +
      z * entry z l i a * singlesRight z k i j m c s +
      singlesBoth z l k i j m a s c := by
  have eq : entry z l i a * entry z k m c * ((#(Correction.core s i j):ℝ)*z^2) =
      ∑ _q ∈ Correction.core s i j, z^2*entry z l i a * entry z k m c := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [eq,product,singlesLeft,singlesRight,singlesBoth,mul_sum,mul_sum]
  simp only [Correction.core,valid,SparseEnds.cut,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold start finish half
  split_ifs <;> ring

theorem double_single (z : ℝ) (l k i j m a s c : ℕ) :
    2 * singlesBoth z l k i j m a s c ≤
      (∑ q ∈ antidiagonal s, (single z l a (edge i) q)^2) +
      ∑ q ∈ antidiagonal s, (single z k c (rev j m) q)^2 := by
  rw [singlesBoth,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  nlinarith only [sq_nonneg (single z l a (edge i) q-single z k c (rev j m) q)]

theorem sharp_single (hz : 0 < z) (ha : 0 < a) (hc : 0 < c) (l k j s : ℕ)
    (f : a ≤ i) (g : c ≤ m) :
    singlesBoth z l k i j m a s c ≤ z^2*(SparseEnds.side z a+SparseEnds.side z c) := by
  linarith only [double_single z l k i j m a s c,
    (first_channel i).once hz ha l s f,(last_channel j m).once hz hc k s g]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
