module
public import WordBases.ShiftMany

/-! Uniform exponential lower bounds along infinite sequences of
profiles. All bounds concern new unordered word sets at the first offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {d p r : ℕ}

theorem central_bound (hp : 0<p) (hr : 2*p<r) (h : 4*d+3+p+1=2*p*r)
    (dim : q+(2*d+7)=width (4*d+3) p r) :
    2^(4*d+2) ≤ (4*d+3)*(added 0 q (2*d+6)).ncard := by
  have l := lower_bound hp (show 0<4*d+3 by omega) h dim
  have c : Nat.centralBinom (2*d+1) ≤ (added 0 q (2*d+6)).ncard := by
    apply le_trans (Nat.le_mul_of_pos_left _ (show 0<r-2*p by omega))
    rwa [Nat.centralBinom,show 2*(2*d+1)=4*d+3-1 by omega]
  have low := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2*d+1)
  rw [show 4=(2:ℕ)^2 by decide,← pow_mul,show 2*(2*d+1)=4*d+2 by omega] at low
  exact low.trans (Nat.mul_le_mul_left _ c)

theorem squares (s : ℕ) (hs : 1≤s) :
    2^(64*s^2+4*s-2) ≤ (64*s^2+4*s-1)*
      (added 0 (96*s^2+30*s-4) (32*s^2+2*s+4)).ncard := by
  let d := 16*s^2+s-1
  have f : d+1=16*s^2+s := by unfold d;omega
  have h : 4*d+3+4*s+1=2*(4*s)*(8*s+1) := by nlinarith
  have dim : (96*s^2+30*s-4)+(2*d+7)=width (4*d+3) (4*s) (8*s+1) := by
    unfold width;omega
  have l := central_bound (show 0<4*s by omega) (by omega) h dim
  rwa [show 64*s^2+4*s-2=4*d+2 by omega,show 64*s^2+4*s-1=4*d+3 by omega,
    show 32*s^2+2*s+4=2*d+6 by omega]

theorem sixteen (d : ℕ) (hd : 1≤d) :
    16^d ≤ 3*(added 0 (10*d+4) (2*d+6)).ncard := by
  have g := six_family (2*d+1) d (by omega) (by omega)
  rw [show 2*d+1-1=2*d by omega,show 6*(2*d+1)-2*d-2=10*d+4 by omega,
    show 2*(2*d+1)-1=2*(2*d)+1 by omega] at g
  have ge : (2*(2*d)).choose (2*d) ≤ (2*(2*d)+1).choose (2*d+1) := by
    rw [Nat.choose_succ_succ'];omega
  have x := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2*d)
  rw [Nat.centralBinom,pow_mul] at x
  calc
    _ ≤ _ := x
    _ ≤ 3*(2*d*(2*(2*d)+1).choose (2*d+1)) := by
      rw [← mul_assoc (3:ℕ) (2*d)];exact Nat.mul_le_mul (by omega) ge
    _ ≤ _ := Nat.mul_le_mul_left _ g

theorem example_65 : 831402 ≤ (added 0 50 14).ncard := by
  exact six_family 10 4 (by decide) (by decide)

end WordBases.Pieces.WindowPoly.Path.Shift
