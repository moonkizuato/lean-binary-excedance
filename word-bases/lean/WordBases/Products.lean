module
public import WordBases.Gap

/-! Products of independent terminal triples. The recursive score reads the
weights from the left. A triple ending a long piece contributes 6 or 7.
All other positions contribute 1. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open SequenceProofs RisingRows
open scoped ENat
variable {m n p q : ℕ} {b : Fin m → ℕ} {c : Fin n → ℕ}

/-- Glue two collections with the full indexed length guarantees. -/
theorem many.product (s : many b p) (t : many c q) :
    many (Fin.append b (fun i => c i+m)) (p*q) := by
  obtain ⟨X,ix,hx⟩ := s
  obtain ⟨Y,iy,hy⟩ := t
  refine ⟨fun i => join (X i.divNat) (Y i.modNat),?_,?_⟩
  · intro i j e
    obtain ⟨a,d⟩ := join_injective (hx i.divNat).1 (hx j.divNat).1 e
    apply (finProdFinEquiv (m:=p) (n:=q)).symm.injective
    rw [finProdFinEquiv_symm_apply,finProdFinEquiv_symm_apply,ix _ _ a,iy _ _ d]
  intro i
  obtain ⟨u,w,l⟩ := hx i.divNat
  obtain ⟨v,z,h⟩ := hy i.modNat
  refine ⟨join_unit u v,?_,?_⟩
  · intro j
    change wt (join (X i.divNat) (Y i.modNat) j) = _
    cases j using Fin.addCases with
    | left j => rw [join_left,Fin.append_left,w]
    | right j => rw [join_right,Fin.append_right,wt_append,z]
  · intro j
    change join (X i.divNat) (Y i.modNat) j < _
    cases j using Fin.addCases with
    | left j =>
      rw [join_left]
      have := extra_mono (show i.divNat.val ≤ i.val from Nat.div_le_self i.val q)
      exact lt_of_lt_of_le (l j) (Nat.pow_le_pow_right (by decide) (by omega))
    | right j =>
      rw [join_right,appendOnes,add_assoc,pow_add]
      have g := extra_mono (show i.modNat.val ≤ i.val from Nat.mod_le i.val q)
      have bound : Y i.modNat j + 1 ≤ 2^(n+extra i.val) :=
        lt_of_lt_of_le (h j) (Nat.pow_le_pow_right (by decide) (by omega))
      have := Nat.mul_le_mul_left (2^m) bound
      have pos : 0 < 2^m * 2^(n+extra i.val) := by positivity
      omega

def drop (b : Fin (m+1) → ℕ) : Fin m → ℕ := fun i => b i.succ-1

/-- The only nontrivial factors are the two local profiles of length three. -/
def factor {m : ℕ} (b : Fin m → ℕ) : ℕ :=
  if h : 3 ≤ m then
    if b ⟨1,by omega⟩=2 ∧ b ⟨2,by omega⟩=2 then
      if b ⟨0,by omega⟩=1 then 6 else if b ⟨0,by omega⟩=2 then 7 else 1
    else 1
  else 1

/-- Shift every successive window down by the number of preceding rows. -/
def score : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 1
  | _+1, b => factor b * score (drop b)

private theorem drop_ok {b : Fin (m+1) → ℕ} (ok : b ∈ Profiles.allowed (m+1)) :
    drop b ∈ Profiles.allowed m := by
  refine ⟨fun {_ _} h => Nat.sub_le_sub_right (ok.1 (Fin.succ_le_succ_iff.mpr h)) _,?_⟩
  intro i
  have t := ok.2 i.succ
  rw [Fin.val_succ] at t
  unfold drop
  omega

private theorem same {r : ℕ} (e : m=n)
    (t : ∀ (i : Fin m) (j : Fin n), i.val=j.val → b i=c j) (h : many b r) : many c r := by
  subst n
  have eq : b=c := funext fun i => t i i rfl
  exact eq ▸ h

private theorem head {b : Fin (m+3) → ℕ} (a : ℕ)
    (x : b ⟨0,by omega⟩=a) (y : b ⟨1,by omega⟩=2) (z : b ⟨2,by omega⟩=2)
    (ok : b ∈ Profiles.allowed (m+3)) (u : many ![a,2,2] p)
    (v : many (drop (drop (drop b))) q) : many b (p*q) := by
  apply same (Nat.add_comm 3 m) _ (u.product v)
  intro i j e
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    rw [Fin.val_castAdd] at e
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · rw [show j=⟨0,by omega⟩ from Fin.ext e.symm,x];rfl
    · rw [show j=⟨1,by omega⟩ from Fin.ext e.symm,y];rfl
    · rw [show j=⟨2,by omega⟩ from Fin.ext e.symm,z];rfl
  | right i =>
    rw [Fin.append_right]
    rw [Fin.val_natAdd] at e
    have same : i.succ.succ.succ=j := by
      apply Fin.ext
      rw [Fin.val_succ,Fin.val_succ,Fin.val_succ]
      omega
    have l := (ok.2 j).1
    simp only [drop,same]
    omega

/-- Each nontrivial factor covers three consecutive rows. The next two
windows then have trivial factors, so there is no double counting. -/
private theorem absent {b : Fin (m+3) → ℕ}
    (z : b ⟨2,by omega⟩=2) :
    factor (drop b) = 1 ∧ factor (drop (drop b)) = 1 := by
  constructor
  · unfold factor
    split
    · have h : drop b ⟨1,by omega⟩ = 1 := by
        change b ⟨2,by omega⟩ - 1 = 1
        rw [z]
      rw [h]
      simp
    · rfl
  · unfold factor
    split
    · have h : drop (drop b) ⟨0,by omega⟩ = 0 := by
        change b ⟨2,by omega⟩ - 1 - 1 = 0
        rw [z]
      rw [h]
      simp
    · rfl

/-- Independent choices in all long pieces, preserving the length bounds. -/
theorem blocks (b : Fin m → ℕ) (ok : b ∈ Profiles.allowed m) : many b (score b) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [score]
      exact first (by rwa [Profiles.actual_eq])
    | succ m =>
      rw [score]
      by_cases h : factor b=1
      · rw [h,one_mul]
        exact pad ok (ih _ (by omega) _ (drop_ok ok))
      rcases m with _|_|n
      · exact (h (by simp [factor])).elim
      · exact (h (by simp [factor])).elim
      have pat : b ⟨1,by omega⟩=2 ∧ b ⟨2,by omega⟩=2 := by
        by_contra no
        exact h (by rw [factor,dite_eq_left (by omega),ite_eq_right no])
      obtain ⟨a,d⟩ := absent pat.2
      rw [score,score,a,d,one_mul,one_mul]
      have right := ih n (by omega) _ (drop_ok (drop_ok (drop_ok ok)))
      by_cases s : b ⟨0,by omega⟩=1
      · rw [show factor b=6 by
          rw [factor,dite_eq_left (by omega),ite_eq_left pat,ite_eq_left s]]
        exact head 1 s pat.1 pat.2 ok six_start right
      · have u : b ⟨0,by omega⟩=2 := by
          by_contra no
          exact h (by
            rw [factor,dite_eq_left (by omega),ite_eq_left pat,ite_eq_right s,ite_eq_right no])
        rw [show factor b=7 by
            rw [factor,dite_eq_left (by omega),ite_eq_left pat,ite_eq_right s,ite_eq_left u]]
        exact head 2 u pat.1 pat.2 ok seven_start right

/-- There are at least score b choices with at most m+5 bits in each row. -/
theorem blocks_bound (h : b ∈ Profiles.actual m) :
    (score b : ℕ∞) ≤ (limited b (m+5)).encard := by
  have p := blocks b (Profiles.actual_eq m ▸ h)
  refine (p.lower le_rfl).trans (Set.encard_le_encard ?_)
  rintro S ⟨u,l⟩
  have a : extra (score b-1) ≤ 5 := by unfold extra; split_ifs <;> omega
  exact ⟨u,fun x hx => lt_of_lt_of_le (l x hx) (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A concrete six-word profile with forty-two certified examples. -/
theorem forty_two :
    42 ≤ (limited ![1,2,2,5,5,5] 11).encard := by
  have ok : ![1,2,2,5,5,5] ∈ Profiles.actual 6 := by
    rw [Profiles.actual_eq]
    constructor
    · intro i j; revert i j; decide
    · decide
  have a := blocks_bound ok
  rwa [show score ![1,2,2,5,5,5] = 42 by decide +kernel,Nat.cast_ofNat] at a

/-- Four independent seven-way choices at the upper arity of the reader. -/
theorem twelve_example :
    2401 ≤ (limited ![2,2,2,5,5,5,8,8,8,11,11,11] 17).encard := by
  have ok : ![2,2,2,5,5,5,8,8,8,11,11,11] ∈ Profiles.actual 12 := by
    rw [Profiles.actual_eq]
    constructor
    · intro i j; revert i j; decide +kernel
    · decide +kernel
  have a := blocks_bound ok
  rwa [show score ![2,2,2,5,5,5,8,8,8,11,11,11] = 2401 by decide +kernel,Nat.cast_ofNat] at a

end Multiplicity
end WordBases
