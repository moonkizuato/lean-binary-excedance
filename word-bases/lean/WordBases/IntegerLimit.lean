module
public import WordBases.BaseError

/-! Convergence without analytic imports. The tolerance is tested at
every reciprocal positive integer, after clearing denominators. -/
@[expose] public section
namespace WordBases.Pieces

def AtRate (f : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, ∃ N, ∀ m≥N, (k:ℤ) * |180*(f m:ℤ)-(r:ℤ)*3^m| ≤ 3^m

theorem model_converges (A : ℕ) : AtRate (modelCount A) (A+42) := by
  intro k
  let E := (1620:ℤ)*(((A:ℤ)-38)^2+400)
  have pos : 0≤E := by unfold E;positivity
  let C := (k:ℤ)^2*E
  have posC : 0≤C := mul_nonneg (sq_nonneg _) pos
  refine ⟨C.natAbs*5+2,?_⟩
  intro m hm
  have h := beats_all (x:=5) (y:=9) (by decide) (by decide) C.natAbs m (by omega)
  have g : (5:ℤ)^m*(C.natAbs:ℤ) < 9^m := by exact_mod_cast h
  rw [Int.natAbs_of_nonneg posC] at g
  have small : (modelError A m)^2 ≤ E*5^(m-2) := by
    have h' : 4 * (modelError A m)^2 ≤ E*5^(m-2) := model_bound A (by omega)
    linarith [sq_nonneg (modelError A m)]
  rw [Nat.cast_add,Nat.cast_ofNat]
  change (k:ℤ)*|modelError A m| ≤ 3^m
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  calc
    _ ≤ (k:ℤ)^2*(E*5^(m-2)) := mul_le_mul_of_nonneg_left small (sq_nonneg _)
    _ = 5^(m-2)*C := by unfold C;ring
    _ ≤ 5^m*C := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:ℤ)≤5) (by omega)) posC
    _ ≤ 9^m := g.le
    _ = ((3:ℤ)^m)^2 := by rw [← pow_mul,mul_comm, pow_mul];norm_num

theorem rate_unique {f : ℕ → ℕ} {r s : ℕ} (h : AtRate f r) (g : AtRate f s) : r=s := by
  have le (a b : ℕ) (p : AtRate f a) (q : AtRate f b) : b≤a := by
    obtain ⟨N,u⟩ := p 3
    obtain ⟨M,v⟩ := q 3
    let m := max N M
    have left := u m (le_max_left _ _)
    have right := v m (le_max_right _ _)
    by_contra! bad
    have pos : 0<(3:ℤ)^m := by positivity
    have t : (a:ℤ)+1≤(b:ℤ) := by omega
    have diff := mul_le_mul_of_nonneg_right t pos.le
    push_cast at left right
    linarith [le_abs_self (180*(f m:ℤ)-(a:ℤ)*3^m),neg_le_abs (180*(f m:ℤ)-(b:ℤ)*3^m)]
  exact le_antisymm (le s r g h) (le r s h g)

end WordBases.Pieces
