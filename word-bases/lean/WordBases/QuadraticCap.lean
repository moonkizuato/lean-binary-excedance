module
public import Mathlib.Data.Nat.Choose.Vandermonde
public import WordBases.NodeGrid

/-! No heavy node can exceed s+2K^2 when there are at least K
heavy rows and the common polynomial cost has degree at most K. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {s t q K : ℕ}

private theorem ascending (K a r : ℕ) (l : r≤K) :
    (a+K)^r * r.factorial ≤ K^r * (a+1).ascFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have z : (a+K)*(r+1) ≤ K*(a+1+r) := by nlinarith
    rw [pow_succ,pow_succ,Nat.factorial_succ,Nat.ascFactorial_succ]
    convert Nat.mul_le_mul (ih (by omega)) z using 1 <;> ring

theorem choose_lower (a : K≤s) : s^K ≤ K^K * s.choose K := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' a
  have h := ascending K u K le_rfl
  rw [Nat.ascFactorial_eq_factorial_mul_choose,mul_left_comm (K^K),mul_comm _ K.factorial] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

theorem quadratic_cost (pos : 0<K) (big : K≤s) (lo : q≤K) :
    (s+q)^K ≤ (s+2*K*K).choose s := by
  have h : K ≤ 2*K*K := by nlinarith
  have a : (s+q)^K ≤ s.choose K * (2*K*K).choose K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K^K*K^K by positivity)
    calc
      _ = (K*K*(s+q))^K := by rw [mul_pow,mul_pow]
      _ ≤ (s*(2*K*K))^K := Nat.pow_le_pow_left (by
        have := Nat.mul_le_mul_left (K*K) (lo.trans big)
        nlinarith) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul (choose_lower big) (choose_lower h)
      _ = _ := by ring
  rw [Nat.add_choose_eq]
  rw [← Nat.choose_symm big] at a
  exact a.trans (single_le_sum (f:=fun ij : ℕ × ℕ => s.choose ij.1 * (2*K*K).choose ij.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr
      (show (s-K,K).1+(s-K,K).2=s from Nat.sub_add_cancel big)))

theorem degree_cost (pos : 0<s) (h : t≤s) (deg : q*t≤K) :
    windowCost s (s-t) q ≤ (s+q)^K := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' h
  have first : ∏ i : Fin b,
      (if (Fin.castAdd t i).val<b then 1 else ((Fin.castAdd t i).val+2).ascFactorial q) = 1 := by
    exact prod_eq_one fun i _ => ite_eq_left i.isLt
  rw [windowCost,Nat.add_sub_cancel,Fin.prod_univ_add,first,one_mul]
  calc
    _ ≤ ∏ _ : Fin t, (b+t+q)^q := by
      apply prod_le_prod
      intro i _
      rw [Fin.val_natAdd,ite_eq_right (by omega)]
      exact (Nat.ascFactorial_le_pow_add (b+i.val+1) q).trans (Nat.pow_le_pow_left (by omega) _)
    _ = (b+t+q)^(q*t) := by rw [prod_const,card_univ,Fintype.card_fin,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) deg

theorem quadratic_node {k : Fin s → ℕ} (pos : 0<K) (big : K≤s)
    (lo : q≤K) (h : t≤s) (deg : q*t≤K) (inj : Function.Injective k)
    (v : volume k ∣ windowCost s (s-t) q) (i : Fin s) : k i+1 ≤ s+2*K*K := by
  have hi := (Nat.le_of_dvd (windowCost_pos _ _ _) v).trans
    ((degree_cost (by omega) h deg).trans (quadratic_cost pos big lo))
  have b := (volume_bounds_node inj i).trans hi
  by_contra! bad
  cases s with
  | zero => omega
  | succ r =>
    apply not_lt.mpr b
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose (r+1) bad)
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

end WordBases.Pieces.WindowPoly
