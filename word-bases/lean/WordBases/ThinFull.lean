module
public import WordBases.OddPath
public import WordBases.Minimum

/-! Full rows containing at most one zero, at arbitrary height. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Thin
variable {h k n : ℕ} {x y z : Row}

theorem pure (w : wt n=h) (p : n+1=2^h) : lead h n=(1,0,0) := by
  induction h generalizing n with
  | zero =>
    have : n=0 := by simp at p; omega
    subst n; rfl
  | succ h ih =>
    rw [pow_succ] at p
    have e : n=2*(n/2)+1 := by omega
    have a : wt (n/2)=h := by
      have g := w
      conv_lhs at g => rw [e,wt_odd]
      omega
    conv_lhs => rw [e,lead_one a.le]
    exact ih a (by omega)

def Shape (v : Row) : Prop :=
  v=(1,0,0) ∨ ∃ k : ℕ, 1≤k ∧ v=gap k (1,0,0)

theorem shapes (n : ℕ) (cap : n<2^(wt n+1)) : Shape (lead (wt n) n) := by
  induction n using Nat.binaryRec with
  | zero => exact .inl rfl
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,pow_succ] at cap
      change 2*n+1 < 2^(wt n+1)*2 at cap
      rw [Nat.bit_true,wt_odd,lead_one le_rfl]
      exact ih (by omega)
    | false =>
      by_cases p : n=0
      · subst n; exact .inl rfl
      have pos := wt_positive p
      rw [Nat.bit_false,wt_even,pow_succ] at cap
      change 2*n < 2^wt n * 2 at cap
      have ee := (Pieces.weight_ceiling (x:=n) (L:=wt n) (by omega)).2 rfl
      rw [Nat.bit_false,wt_even,lead_zero _ pos,pure rfl ee]
      exact .inr ⟨_,pos,rfl⟩

def Small (v : Row) : Prop := v=(1,0,0) ∨ v=(2,1,0) ∨ v=(3,3,1)

theorem single_odd (w : wt n=h) (hi : 3≤h) (cap : n<2^(h+1))
    (s : Small (lead h n)) : n%2=1 := by
  by_contra no
  have e : n=2*(n/2) := by omega
  have r : wt (n/2)=h := by
    conv_lhs at w => rw [e,wt_even]
    exact w
  rw [pow_succ] at cap
  have t := (Pieces.weight_ceiling (x:=n/2) (L:=h) (by omega)).2 r
  rw [e,lead_zero _ (by omega : 0<h),pure r t] at s
  simp only [Small,gap,Prod.mk.injEq,mul_one] at s
  omega

private theorem first_dvd (a : PrimitiveRow (gap k (1,0,0))) : (k+1:ℤ) ∣ 6 := by
  obtain ⟨t,e⟩ := a
  refine ⟨6*t.1+3*(k:ℤ)*t.2.1+2*tri k*t.2.2,?_⟩
  simp only [gap,dot,mul_zero,mul_one,add_zero] at e
  have a := twice (k+1)
  push_cast at a
  linarith only [e,congrArg (fun c : ℤ => c*t.2.1) a,
    congrArg (fun c : ℤ => c*t.2.2) (common k)]

theorem first_height (h : 1≤k) (p : PrimitiveRow (gap k (1,0,0))) : k=1 ∨ k=2 ∨ k=5 := by
  have d := first_dvd p
  have cap := Int.le_of_dvd (by decide : (0:ℤ)<6) d
  have k4 : k≠4 := by rintro rfl; norm_num at d
  have k3 : k≠3 := by rintro rfl; norm_num at d
  omega

private theorem options (s : Shape x) (p : PrimitiveRow x) :
    Small x ∨ x=(6,15,20) := by
  rcases s with rfl|⟨k,h,rfl⟩
  · exact .inl (.inl rfl)
  rcases first_height h p with rfl|rfl|rfl
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr rfl))
  · exact .inr rfl

theorem reduce_pair (sy : Shape y) (sz : Shape z)
    (vol : det x y z=1 ∨ det x y z= -1) : Small y ∧ Small z := by
  have a : PrimitiveRow y := by
    rcases vol with d|d
    · exact ⟨cross z x,by change det y z x=1;unfold det at d ⊢; linarith⟩
    exact ⟨cross x z,by change det y x z=1;unfold det at d ⊢; linarith⟩
  have b : PrimitiveRow z := by
    rcases vol with d|d
    · exact ⟨cross x y,by change det z x y=1;unfold det at d ⊢; linarith⟩
    exact ⟨cross y x,by change det z y x=1;unfold det at d ⊢; linarith⟩
  rcases options sy a with t|rfl <;> rcases options sz b with s|rfl
  · exact ⟨t,s⟩
  · rcases t with rfl|rfl|rfl <;> norm_num [det] at vol <;> omega
  · rcases s with rfl|rfl|rfl <;> norm_num [det] at vol <;> omega
  · norm_num [det] at vol

end Thin

end WordBases.Window.Head
