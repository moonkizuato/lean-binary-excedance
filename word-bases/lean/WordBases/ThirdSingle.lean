module
public import WordBases.ThirdPlane

/-! The fixed rows cannot both lie in the plane forced by a single
suffix zero at ambient height three. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {x y z : Row} {t : ℤ} {m n : ℕ}

private theorem small_ratio (w : wt n=2) :
    (lead 2 n).2.1 < 3*(lead 2 n).1 := by
  induction n using Nat.binaryRec with
  | zero => simp at w
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even] at w
      rw [Nat.bit_false,lead_zero _ (by decide : 0<2)]
      simp [gap,tri]
      linarith [ih w]
    | true =>
      rw [Nat.bit_true,wt_odd] at w
      have p : wt n=1 := by omega
      rw [Nat.bit_true,lead_one (h:=1) p.le,(one_only p).1]
      change (n:ℤ)-1<3*n
      omega

def Ends (t : ℤ) (x : Row) : Prop :=
  (t= -1 ∧ x=(3,3,1)) ∨ (t=0 ∧ (2∣x.1 ∨ Multiple 5 x))

private theorem at_two (w : wt n=2) (p : OnLine t (lead 2 (2*n))) :
    Ends t (lead 2 (2*n)) := by
  have g : Fixed (lead 2 (2*n)) := by simpa only [wt_even,w] using fixed_lead (2*n)
  have f : Fixed (lead 2 n) := by simpa only [w] using fixed_lead n
  by_cases t0 : t=0
  · refine .inr ⟨t0,.inl ?_⟩
    rw [lead_zero _ (by decide : 0<2)] at p ⊢
    simp [OnLine,t0,line,gap,tri] at p ⊢
    omega
  have aa : 3 ≤ (lead 2 (2*n)).1 := by
    rw [lead_zero _ (by decide : 0<2)]
    simp [gap]
    linarith [f.bounds.first]
  have bb : (lead 2 (2*n)).1 ≤ (lead 2 (2*n)).2.1 := by
    rw [lead_zero _ (by decide : 0<2)]
    simp [gap,tri]
    linarith [f.bounds.middle]
  have u := two_invariant (n:=2*n) (by rw [wt_even,w])
  have d := small_ratio (n:=2*n) (by rw [wt_even,w])
  generalize e : lead 2 (2*n)=v at p aa bb g u d ⊢
  have eq : 3*t*(2-v.1)=2*v.1-v.2.1 := by
    unfold OnLine fan line at p
    rw [show v.1-2*v.2.1+2*v.2.2=2-v.1 by omega] at p
    exact p
  have neg : t≤ -1 := by
    by_contra ht
    have : 1≤t := by omega
    nlinarith
  have ab : v.1=v.2.1 := by nlinarith
  have val : v=(3,3,1) := g.bounds.shape.elim (fun l => by omega) (fun r => r.2.2 ab)
  rw [val] at eq
  exact .inl ⟨by norm_num at eq; omega,val⟩

theorem onLine_cases (p : OnLine t (lead (wt n) n)) : Ends t (lead (wt n) n) := by
  induction n using Nat.binaryRec with
  | zero =>
    exact (low_line (fixed_lead 0) (by decide +kernel) p).elim
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,lead_one le_rfl] at p ⊢
      exact ih p
    | false =>
      rw [Nat.bit_false,wt_even] at p ⊢
      by_cases e : n=0
      · subst n; simpa using ih (by simpa using p)
      have w := wt_positive e
      have f := fixed_lead n
      by_cases one : wt n=1
      · have L : wt (2*n)=1 := by rw [wt_even,one]
        have g := fixed_lead (2*n)
        rw [one] at p
        rw [L] at g
        exact (low_line g (by rw [(one_only L).1]; simp) p).elim
      by_cases two : wt n=2
      · rw [two] at p ⊢
        exact at_two two p
      rw [lead_zero _ w] at p ⊢
      by_cases three : wt n=3
      · rw [three] at f p
        exact (third_line f p).elim
      obtain ⟨j,h⟩ : ∃ j, wt n=j+4 := ⟨wt n-4,by omega⟩
      rw [h] at f p ⊢
      have q := far_line f j p
      exact .inr ⟨q.1,.inr q.2⟩

end WordBases.Window.Head
