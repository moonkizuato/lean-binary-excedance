module
public import WordBases.GapNecessary

/-! At every height at least two the bound of two is attained.
The consecutive choices 0 and 1 determine all three words. -/
@[expose] public section
namespace WordBases.Window
open SequenceProofs RisingRows Head

variable {h s r m n : ℕ}

private theorem lifted_minor {a b c : ℕ} (w₁ : wt a≤2) (w₂ : wt b≤2)
    (w₃ : wt c≤2) (j : ℕ) :
    minor (j+2) (appendOnes a j) (appendOnes b j) (appendOnes c j) = minor 2 a b c := by
  induction j with
  | zero => simp [appendOnes]
  | succ j ih =>
    rw [← add_final,← add_final,← add_final,show j+1+2=j+2+1 by omega,
      minor_append,ih] <;> rw [wt_append] <;> omega

theorem twin_value (j i : ℕ) :
    minor (j+2) (stretch (j+1) (2^(j+1)-1) i) (appendOnes 6 j) (appendOnes 10 j) =
      2*(2:ℤ)^i-3 := by
  have pos := Nat.two_pow_pos (j+1)
  have h : 2^(j+1)-1 < 2^(j+1) := by omega
  have a : 2^(j+1)-1=appendOnes 1 j := by rw [appendOnes,pow_succ]
  have b : 2^(j+1)+(2^(j+1)-1)=appendOnes 3 j := by
    rw [appendOnes,pow_succ] at *
    omega
  have m : wt 6 ≤ 2 := by decide +kernel
  have n : wt 10 ≤ 2 := by decide +kernel
  rw [minor_stretch h,b,a,lifted_minor (a:=3) (by decide +kernel) m n,
    lifted_minor (a:=1) (by decide +kernel) m n,
    show minor 2 3 6 10= -1 by decide +kernel,show minor 2 1 6 10= -3 by decide +kernel]
  ring

theorem sharp_first_gap (j : ℕ) :
    validGaps (j+2) (j+1) (2^(j+1)-1) (appendOnes 6 j) (appendOnes 10 j) = {0,1} := by
  ext i
  change (minor _ (stretch _ _ i) _ _)^2=1 ↔ i∈({0,1} : Set ℕ)
  rw [twin_value]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with rfl|rfl|e
  · decide
  · decide
  have h := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).monotone e
  constructor
  · intro p
    have := unit_sign_local p
    norm_num at h
    omega
  · omega
where
  unit_sign_local {x : ℤ} (p : x^2=1) : x=1 ∨ x= -1 := by
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at p
    tauto

theorem TwinPattern.exact (t : TwinPattern h s r m n) : validGaps h s r m n={0,1} := by
  obtain ⟨j,rfl,rfl,w,p⟩ := t
  rw [show r=2^(j+1)-1 by omega]
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sharp_first_gap j
  · rw [← sharp_first_gap j]
    ext i
    simp only [validGaps,Set.mem_ofPred_eq]
    rw [reversed_minor _ _ (appendOnes 6 j) _,neg_sq]

theorem first_two_iff (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h) :
    (0 ∈ validGaps h s r m n ∧ 1 ∈ validGaps h s r m n) ↔ TwinPattern h s r m n := by
  constructor
  · exact fun ⟨p,q⟩ => twin_necessary bound width wr wm wn p q
  · intro u
    simp [u.exact]

end WordBases.Window
