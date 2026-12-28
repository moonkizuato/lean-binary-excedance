module
public import WordBases.ManyLights

/-! A uniform bound on the excess of each heavy node over the row count. It applies simultaneously
to all whole profiles with at most K initial solutions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {s K q t : ℕ}

/-- A single factorial, independent of the row count and the number of cuts. -/
def delayLimit (K : ℕ) := K.factorial

theorem windowCost_pos (s b q : ℕ) : 0 < windowCost s b q := by
  refine prod_pos fun i _ => ?_
  split
  · decide
  exact Nat.ascFactorial_pos _ _

private theorem costs (a t q : ℕ) :
    windowCost (a+t) a q = ∏ i : Fin t, (a+i.val+2).ascFactorial q := by
  have first : ∏ i : Fin a,
      (if (Fin.castAdd t i).val<a then 1 else ((Fin.castAdd t i).val+2).ascFactorial q) = 1 := by
    exact prod_eq_one fun i _ => ite_eq_left i.isLt
  rw [windowCost,Fin.prod_univ_add,first,one_mul]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.val_natAdd,ite_eq_right (by omega)]

private theorem slide (a t q : ℕ) :
    windowCost (a+1+t) (a+1) q * (a+2).ascFactorial q =
    windowCost (a+t) a q * (a+t+2).ascFactorial q := by
  rw [costs,costs]
  have e := (Fin.prod_univ_succ (n:=t) (fun i => (a+i.val+2).ascFactorial q)).symm.trans
    (Fin.prod_univ_castSucc (n:=t) (fun i => (a+i.val+2).ascFactorial q))
  rw [mul_comm]
  simp only [Fin.val_zero,add_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last] at e
  refine Eq.trans ?_ e
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [show a+1+i.val=a+(i.val+1) by omega]

private theorem grow (a t q : ℕ) :
    (a+t+1) * (a+t+2).ascFactorial q ≤
      (a+t+1+(t+q).factorial) * (a+2).ascFactorial q := by
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases z : q=0
    · subst q
      simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one]
      have lo : t ≤ t.factorial := Nat.self_le_factorial t
      have h : t * (a+t+1) ≤ (t+1).factorial * (a+2) := by
        rw [Nat.factorial_succ]
        calc
          _ ≤ t * ((t+1) * (a+2)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (t+1)*t*(a+2) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
      nlinarith
    have b : t+1 ≤ (t+q).factorial :=
      (show t+1 ≤ t+q by omega).trans (Nat.self_le_factorial _)
    have h : (a+t+1+(t+q).factorial) * (a+t+2+q) ≤
        (a+t+1+(t+(q+1)).factorial)*(a+2+q) := by
      let F := (t+q).factorial
      have sub : a+t+1+F ≤ F*(a+2+q) := by
        have g := Nat.mul_le_mul_right a (show 1 ≤ F by omega)
        have p := Nat.zero_le (F*q)
        change t+1 ≤ F at b
        nlinarith
      have u := Nat.mul_le_mul (show t ≤ t+q by omega) sub
      rw [← Nat.add_assoc t q 1,Nat.factorial_succ]
      unfold F at u
      nlinarith
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,mul_left_comm,mul_left_comm (a+t+1+_)]
    exact (Nat.mul_le_mul_left _ ih).trans (by
      rw [← mul_assoc,← mul_assoc,mul_comm (a+t+2+q),mul_comm (a+2+q)]
      exact Nat.mul_le_mul_right _ h)

theorem cost_step (s t q : ℕ) :
    (s+1) * windowCost (s+1) (s+1-t) q ≤
      (s+(t+q).factorial+1) * windowCost s (s-t) q := by
  by_cases h : s<t
  · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h.le]
    have d : (s+1) * (s+2).ascFactorial q ≤ (t+q).factorial := by
      calc
        _ ≤ (s+1).factorial * (s+2).ascFactorial q :=
          Nat.mul_le_mul_right _ (Nat.self_le_factorial _)
        _ = _ := Nat.factorial_mul_ascFactorial (s+1) q
        _ ≤ _ := Nat.factorial_le (by omega)
    rw [windowCost,Fin.prod_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,Nat.not_lt_zero,ite_false]
    rw [mul_comm _ ((s+2).ascFactorial q),← mul_assoc]
    exact Nat.mul_le_mul_right _ (d.trans (by omega))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
  rw [show a+t+1=a+1+t by omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_right _ (Nat.ascFactorial_pos (a+1) q)
  rw [mul_assoc,slide]
  have e := Nat.mul_le_mul_right (windowCost (a+t) a q) (grow a t q)
  rw [show a+1+t=a+t+1 by omega,show a+t+(t+q).factorial+1=a+t+1+(t+q).factorial by omega]
  convert e using 1 <;> ring

theorem cost_choose (s t q : ℕ) :
    windowCost s (s-t) q ≤ (s+(t+q).factorial).choose s := by
  induction s with
  | zero => simp [windowCost]
  | succ s ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
    refine (cost_step s t q).trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    rw [Nat.add_one_mul_choose_eq,mul_comm,show s+1+(t+q).factorial=s+(t+q).factorial+1 by omega]

theorem volume_limit {k : Fin s → ℕ}
    (a : q≤K) (h : Function.Injective k) (v : volume k ∣ windowCost s (s-(K-q)) q)
    (i : Fin s) : k i + 1 ≤ s + delayLimit K := by
  have hi := (Nat.le_of_dvd (windowCost_pos _ _ _) v).trans (cost_choose s (K-q) q)
  rw [Nat.sub_add_cancel a] at hi
  cases s with
  | zero => exact Fin.elim0 i
  | succ t =>
    let σ := Tuple.sort k
    have mono : StrictMono (k ∘ σ) :=
      (Tuple.monotone_sort k).strictMono_of_injective (h.comp σ.injective)
    obtain ⟨j,rfl⟩ := σ.surjective i
    have b := volume_span mono
    rw [volume_perm] at b
    have m : k (σ j) ≤ (k ∘ σ) (Fin.last t) := mono.monotone (Fin.le_last j)
    have bad : ¬ (t+1+K.factorial < (k ∘ σ) (Fin.last t)+1) := by
      intro bad
      apply (not_lt.mpr (b.trans hi))
      refine lt_of_lt_of_le ?_ (Nat.choose_le_choose (t+1) bad)
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    unfold delayLimit
    omega

end WordBases.Pieces.WindowPoly
