module
public import WordBases.FoldSpaceRoots

/-! Clear positive denominators once. Both a candidate rate and the change of spacing can then be tested on natural numbers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {a b k p q : ℕ}

def massLeft (b k p : ℕ) := (b*p^k)^2
def massRight (a k p q : ℕ) := a^2*q^k*(k*p^k+2*q^k)
def crossLeft (k p q : ℕ) := k*p*p^(k+1)+2*p^2*q^k
def crossRight (k p q : ℕ) := (k+1)*q*p^(k+1)+2*q^(k+2)

theorem clear_rate (z B b q : ℝ) (k : ℕ) :
    residue z B k*(b*q^k)^2 =
      (b*(B*q)^k)^2-(z*b)^2*q^k*((k:ℝ)*(B*q)^k+2*q^k) := by
  rw [residue,mul_pow B q]
  ring

theorem clear_cross (B q : ℝ) (k : ℕ) :
    cross B k*q^(k+2) =
      ((k:ℝ)*(B*q)*(B*q)^(k+1)+2*(B*q)^2*q^k)-
      (((k:ℝ)+1)*q*(B*q)^(k+1)+2*q^(k+2)) := by
  rw [cross,mul_pow B q (k+1),pow_add q k 2,pow_succ q k,pow_succ B k]
  ring

theorem scale_rate (a k p : ℕ) (hb : 0<b) (hq : 0<q) :
    residue ((a:ℝ)/b) ((p:ℝ)/q) k * ((b:ℝ)*(q:ℝ)^k)^2 =
      (massLeft b k p:ℝ) - (massRight a k p q:ℝ) := by
  rw [clear_rate,div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
      div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
  simp only [massLeft,massRight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]

theorem scale_cross (k p : ℕ) (hq : 0<q) :
    cross ((p:ℝ)/q) k * (q:ℝ)^(k+2) =
      (crossLeft k p q:ℝ) - (crossRight k p q:ℝ) := by
  rw [clear_cross,div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  simp only [crossLeft,crossRight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_succ]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
