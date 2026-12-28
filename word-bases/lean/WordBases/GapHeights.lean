module
public import WordBases.GapBudget

/-! What an initial run of low zeros looks like in ordinary coordinates. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {n : ℕ}

theorem add_final (x j : ℕ) :
    2 * appendOnes x j + 1 = appendOnes x (j+1) := by
  rw [appendOnes,appendOnes,pow_succ',mul_assoc]
  have : 0<2^j*(x+1) := Nat.mul_pos (Nat.two_pow_pos j) (Nat.succ_pos x)
  generalize 2^j*(x+1)=t at this ⊢
  omega

theorem one_only (hw : wt n=1) :
    lead 1 n = ((n:ℤ),(n:ℤ)-1,0) ∧ 1≤n ∧ (n=1 ∨ 2∣n) := by
  induction n using Nat.binaryRec with
  | zero => simp at hw
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even] at hw
      obtain ⟨h,p,_⟩ := ih hw
      rw [Nat.bit_false,lead_zero _ (by decide : 0<1),h]
      refine ⟨?_,?_, .inr (dvd_mul_right _ _)⟩
      simp [gap,tri,tetra]
      ring_nf
      simp
      omega
    | true =>
      rw [Nat.bit_true,wt_odd] at hw
      have zero : n=0 := by
        by_contra h
        have := wt_positive h
        omega
      subst n
      decide +kernel

theorem two_invariant (hw : wt n=2) :
    (lead 2 n).1-(lead 2 n).2.1+(lead 2 n).2.2 = 1 := by
  induction n using Nat.binaryRec with
  | zero => simp at hw
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even] at hw
      rw [Nat.bit_false,lead_zero _ (by decide : 0<2)]
      have := ih hw
      simp [gap,tri,tetra]
      linarith
    | true =>
      rw [Nat.bit_true,wt_odd] at hw
      have w : wt n=1 := by omega
      rw [Nat.bit_true,lead_one (h:=1) w.le,(one_only w).1]
      simp

/-- An ordinary row of weight two with no trailing zero. -/
theorem before_second (w : wt n=2) (z : (lead 2 n).2.2=0) :
    ∃ a : ℕ, n=2*a+1 ∧ 1≤a ∧ (a=1 ∨ 2∣a) ∧ lead 2 n=((a:ℤ),(a:ℤ)-1,0) := by
  let a := n/2
  rcases (show n=2*a ∨ n=2*a+1 by unfold a; omega) with e|e
  · rw [e,wt_even] at w
    have f := (fixed_lead a).bounds
    rw [w] at f
    rw [e,lead_zero _ (by decide : 0<2)] at z
    simp [gap,tri,tetra] at z
    linarith [f.first,f.middle,f.last]
  · rw [e,wt_odd] at w
    have h : wt a=1 := by omega
    obtain ⟨u,p,d⟩ := one_only h
    exact ⟨a,e,p,d,by rw [e,lead_one (h:=1) h.le,u]⟩

/-- The last zero is the only one at height two. -/
def Early (n : ℕ) : Prop :=
  ∃ a j : ℕ, n=appendOnes (4*a+2) j ∧ wt n=j+2 ∧ 1≤a ∧ (a=1 ∨ 2∣a) ∧
    lead (wt n) n=(3*(a:ℤ),5*(a:ℤ)-2,2*(a:ℤ)-1)

theorem Early.more (h : Early n) : Early (2*n+1) := by
  obtain ⟨a,j,e,w,p,d,f⟩ := h
  refine ⟨a,j+1,by rw [e,add_final],by rw [wt_odd,w],p,d,?_⟩
  rw [wt_odd,lead_one le_rfl,f]

theorem early_of_zero (w : wt n=2) (z : (lead 2 n).2.2=0) : Early (2*n) := by
  obtain ⟨a,e,p,d,f⟩ := before_second w z
  refine ⟨a,0,by simp [appendOnes]; omega,by rw [wt_even,w],p,d,?_⟩
  rw [wt_even,w,lead_zero _ (by decide : 0<2),f]
  simp [gap,tri,tetra]
  ring_nf
  simp

end WordBases.Window.Head
