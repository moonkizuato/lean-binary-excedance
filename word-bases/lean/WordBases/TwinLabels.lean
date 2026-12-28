module
public import WordBases.LightLabels

/-! Translating the label restrictions to actual words at any offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Polynomial Finset
variable {m n : ℕ}

def twinProfile (n : ℕ) : Fin (n+2) → ℕ :=
  Fin.cons 1 (fun _ => n+1)

theorem twin_bounds (n : ℕ) (i : Fin (n+2)) :
    i.val≤twinProfile n i ∧ twinProfile n i<n+2 := by
  cases i using Fin.cases with
  | zero => simp [twinProfile]
  | succ i =>
    simp only [twinProfile,Fin.cons_succ,Fin.val_succ]
    omega

theorem twin_not_flat (n : ℕ) (pos : 1≤n) : ¬Flat (twinProfile n) := by
  intro f
  have e := f 0 (0 : Fin (n+1)).succ (Fin.zero_le _) (by simp [twinProfile])
  simp only [twinProfile,Fin.cons_succ,Fin.cons_zero] at e
  omega

theorem letter_first {k : ℕ} (pos : 1≤k) (t : ℕ) : First k (letter k t) := by
  induction t with
  | zero => simpa [letter,appendOnes] using First.start pos
  | succ t ih =>
    have e : letter k (t+1)=2*letter k t+1 := by
      unfold letter appendOnes
      rw [pow_succ',mul_assoc]
      have u : 0 < 2^t*(2*(2^k-1)+1) := by positivity
      omega
    rw [e]
    exact .one ih

private theorem cap_light {W : Fin (n+2) → ℕ} (d : (Tiles.diagonal m W).det^2=1)
    (w : ∀ i, wt (W i)=raised m (twinProfile n) i)
    (small : W 0<2^(wt (W 0)+1)) :
    ∃ a ≤ 1, W 0=letter a (m+1-a) := by
  have e : wt (W 0)=m+1 := by rw [w,raised,twinProfile,Fin.cons_zero]
  obtain ⟨a,_,eq⟩ := small_letter small
  rw [e] at eq
  refine ⟨a,?_,eq⟩
  by_cases z : a=0
  · omega
  have top (i : Fin (n+2)) : wt (W i)<m+(n+2) := by
    rw [w,raised]
    have := twin_bounds n i
    omega
  have g : First a (W 0) := eq.symm ▸ letter_first (by omega) _
  have v := first_divisor W top d 0 g (r:=2) (by omega)
  rw [show modulus 2=2 by decide +kernel] at v
  have b := Nat.le_of_dvd (by decide) v
  omega

private theorem light_coeff (n m a : ℕ) (hi : a≤1) (j : Fin (n+2)) :
    (R (letter a (m+1-a))).coeff (m+j.rev.val+1) =
      lightRow n (a:ℤ) (a+1) j := by
  rw [lightRow,Fin.val_rev]
  split
  · rename_i g
    rw [show m+(n+2-(j.val+1))+1=a+(m+1-a)-1+1 by omega,
      letter_coeff _ _ _ (by omega)]
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> decide
  split
  · rename_i g
    rw [show m+(n+2-(j.val+1))+1=a+(m+1-a)-0+1 by omega,
      letter_coeff _ _ _ (by omega)]
    simp
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (R_degree _)
  rw [letter_weight]
  omega

private theorem heavy_coeff (n m k : ℕ) (lo : k≤m+(n+1)) (j : Fin (n+2)) :
    (R (letter k (m+(n+1)-k))).coeff (m+j.rev.val+1) =
      ((k+1).choose (j.val+1):ℤ) := by
  rw [Fin.val_rev,show m+(n+2-(j.val+1))+1=k+(m+(n+1)-k)-j.val+1 by omega,
    letter_coeff _ _ _ (by omega)]

theorem twin_labels {W : Fin (n+2) → ℕ} (big : 2≤n)
    (d : (Tiles.diagonal m W).det^2=1) (w : ∀ i, wt (W i)=raised m (twinProfile n) i)
    (small : ∀ i, W i<2^(wt (W i)+1)) :
    ∃ (a : ℕ) (k : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))),
      W 0=letter a (m+1-a) ∧
      (∀ i, W i.succ=letter (k i) (m+(n+1)-k i)) ∧
      ((a=0 ∧ k ∘ σ=lastRaised (n+1)) ∨ (a=1 ∧ ∀ i, k (σ i)=i.val)) := by
  obtain ⟨a,ha,p⟩ := cap_light d w (small 0)
  have t (i : Fin (n+1)) : ∃ k≤m+(n+1), W i.succ=letter k (m+(n+1)-k) := by
    have q := small_letter (small i.succ)
    rw [w,raised,twinProfile,Fin.cons_succ] at q
    exact q
  choose k hk form using t
  have ar : lightArray k (a:ℤ) (a+1) =
      (ordinary m W).submatrix id Fin.revPerm := by
    ext i j
    simp only [lightArray,ordinary,Matrix.submatrix_apply,Matrix.of_apply,id_eq,
      Fin.revPerm_apply]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,p,light_coeff _ _ _ ha]
    | succ i => rw [Fin.cons_succ,form,heavy_coeff _ _ _ (hk i)]
  have top (i : Fin (n+2)) : wt (W i)<m+(n+2) := by
    rw [w,raised]
    have := twin_bounds n i
    omega
  have u : (lightArray k (a:ℤ) (a+1)).det^2=1 := by
    rw [ar,Matrix.det_permute',mul_pow,same_det m W top,d]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=n+2))) with e|e <;>
      rw [e] <;> simp
  obtain ⟨σ,g⟩ := light_labels big (by omega) u
  refine ⟨a,k,σ,p,form,?_⟩
  rcases g with ⟨eq,r⟩|⟨eq,r⟩
  · exact Or.inl ⟨by omega,r⟩
  · exact Or.inr ⟨by omega,r⟩

end WordBases.Pieces.WindowPoly
