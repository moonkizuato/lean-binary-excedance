module
public import WordBases.Leading

/-! Shape and divisibility of the two unchanged rows. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

inductive Fixed : Row → Prop
  | low (a : ℤ) (ha : 1 ≤ a) (parity : a=1 ∨ 2 ∣ a) : Fixed (a,a-1,0)
  | next {v : Row} (k : ℕ) (old : Fixed v) : Fixed (gap (k+2) v)

theorem wt_positive {n : ℕ} (hn : n ≠ 0) : 0 < wt n := by
  induction n using Nat.binaryRec with
  | zero => contradiction
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false] at hn ⊢
      rw [wt_even]
      exact ih (by intro h; subst n; exact hn rfl)
    | true => rw [Nat.bit_true,wt_odd]; omega

private theorem level_one {n : ℕ} (hw : wt n = 1) :
    1 ≤ B n 2 ∧ (B n 2 = 1 ∨ 2 ∣ B n 2) := by
  induction n using Nat.binaryRec with
  | zero => simp at hw
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even] at hw
      rw [Nat.bit_false,B_even]
      exact ⟨by have := (ih hw).1; omega, Or.inr (dvd_mul_right _ _)⟩
    | true =>
      rw [Nat.bit_true,wt_odd] at hw
      have hz : n=0 := by
        by_contra ne
        have := wt_positive ne
        omega
      subst n
      rw [Nat.bit_true,B_odd]
      simp

theorem fixed_lead (n : ℕ) : Fixed (lead (wt n) n) := by
  induction n using Nat.binaryRec with
  | zero =>
    simpa [lead,place,rowAt,second,tri] using Fixed.low 1 le_rfl (Or.inl rfl)
  | bit b n ih =>
    cases b with
    | true => rw [Nat.bit_true,wt_odd,lead_one le_rfl]; exact ih
    | false =>
      rw [Nat.bit_false,wt_even]
      by_cases z : n=0
      · simpa [z] using ih
      have p := wt_positive z
      by_cases e : wt n = 1
      · have a := (level_one e).1
        have g := Fixed.low (2*(B n 2 : ℤ)) (by omega) (Or.inr (dvd_mul_right _ _))
        rw [e]
        simpa [lead,place,rowAt,second,tri,B_even] using g
      rw [lead_zero _ p]
      generalize wt n = h at ih e p ⊢
      obtain ⟨j,rfl⟩ : ∃ j, h=j+2 := ⟨h-2,by omega⟩
      exact Fixed.next j ih

structure Bounds (v : Row) : Prop where
  first : 1 ≤ v.1
  middle : 0 ≤ v.2.1
  last : 0 ≤ v.2.2
  start : v.1 = 1 → v.2.1 = 0 ∧ v.2.2 = 0
  strict : v.2.1 < v.1 + v.2.2
  shape : (v.2.1+1=v.1 ∧ v.2.2=0) ∨
    (v.1 ≤ v.2.1 ∧ v.2.1 ≠ 5 ∧ (v.1=v.2.1 → v=(3,3,1)))

private theorem coeff_bounds (k : ℕ) :
    (k+3:ℤ) ≤ tri (k+3) ∧ tri (k+3) < (k+3:ℤ)+tetra (k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3=k+3+1 by omega,show tri (k+3+1) = tri (k+3) + (k+3:ℕ) by rfl,
      show tetra (k+3+1) = tetra (k+3)+tri (k+3) by rfl]
    push_cast
    omega

private theorem after_two {a b c : ℤ} (hb : Bounds (a,b,c)) :
    Bounds (gap 2 (a,b,c)) := by
  rcases hb with ⟨ha,hb,hc,hs,hi,shape⟩
  simp only at ha hb hc hs hi shape
  have form : gap 2 (a,b,c) = (3*a,3*a+2*b,a+b+c) := by
    simp [gap,tri,tetra]
  rw [form]
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega,
    Or.inr ⟨?_,?_,?_⟩⟩
  · dsimp; omega
  · dsimp
    by_cases h : a=1
    · have := hs h
      omega
    omega
  · dsimp
    intro h
    have low : b=0 := by omega
    simp only [Prod.mk.injEq]
    omega


private theorem after_more {a b c : ℤ} (hb : Bounds (a,b,c)) (k : ℕ) :
    Bounds (gap (k+3) (a,b,c)) := by
  rcases hb with ⟨ha,hb,hc,_,_,_⟩
  simp only at ha hb hc
  obtain ⟨ht,_⟩ := coeff_bounds k
  obtain ⟨_,hh⟩ := coeff_bounds (k+1)
  have eq : k+1+3 = k+3+1 := by omega
  rw [eq] at hh
  push_cast at hh
  rw [show (k:ℤ)+1+3=(k:ℤ)+3+1 by ring] at hh
  have e : tri (k+3+1) = tri (k+3)+(k+3:ℤ) := by rw [tri]; push_cast; rfl
  have kn : 0 ≤ (k:ℤ) := Int.natCast_nonneg _
  have x1 : (k+3:ℤ)*b ≥ 0 := mul_nonneg (by omega) hb
  have x2 : (k+3:ℤ)*b ≤ tri (k+3)*b := mul_le_mul_of_nonneg_right ht hb
  have x3 : 0 ≤ (k+3-1:ℤ)*c := mul_nonneg (by omega) hc
  have x4 : (k+3+1:ℤ)*a ≥ 4 := by nlinarith
  have x5 : tri (k+3+1)*a ≥ 6 := by nlinarith
  have x6 : (k+3+1:ℤ)*a < tri (k+3+1)*a :=
    mul_lt_mul_of_pos_right (by omega) (by omega)
  have x7 := mul_lt_mul_of_pos_right hh (show 0<a by omega)
  rw [add_mul] at x7
  unfold gap
  push_cast
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega,
    by dsimp; omega, Or.inr ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩⟩

theorem Fixed.bounds {x : Row} (f : Fixed x) : Bounds x := by
  induction f with
  | low a ha _ =>
    exact ⟨ha,by dsimp; omega,le_rfl,by dsimp; omega,by dsimp; omega,Or.inl ⟨by dsimp; omega,rfl⟩⟩
  | @next v k _ ih =>
    obtain ⟨a,b,c⟩ := v
    cases k with
    | zero => exact after_two ih
    | succ k => exact after_more ih k

end WordBases.Window.Head
