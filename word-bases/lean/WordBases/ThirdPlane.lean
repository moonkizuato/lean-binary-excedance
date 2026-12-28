module
public import WordBases.GapTwins

/-! The plane forced if the only zero of the suffix occurs at
ambient height three. Ordinary rows of weight h are used throughout. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {x y z : Row} {k n : ℕ} {t : ℤ}

def fan (x : Row) := x.1-2*x.2.1+2*x.2.2
def line (x : Row) := 2*x.1-x.2.1
def OnLine (t : ℤ) (x : Row) := 3*t*fan x=line x

theorem tri_grows (i j : ℕ) : tri j ≤ tri (i+j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j=i+j+1 by omega,tri]
    omega

theorem Fixed.alternatives (f : Fixed x) :
    (x.2.1=x.1-1 ∧ x.2.2=0 ∧ (x.1=1 ∨ 2∣x.1)) ∨
      (x.1≤x.2.1 ∧ 3≤x.1 ∧ x.1≤3*x.2.2 ∧ (x.2.1=3 ∨ 6≤x.2.1)) := by
  cases f with
  | low a p q => exact .inl ⟨rfl,rfl,q⟩
  | @next v i g =>
    right
    let k := i+2
    have a := g.bounds.first
    have b := g.bounds.middle
    have c := g.bounds.last
    have hk : (2:ℤ)≤k := by unfold k; omega
    have na : 0≤v.1 := by omega
    have ts := (tri_min (show 2≤k by omega)).1
    have step : tri (k+1) = tri k + k := rfl
    have triA : (k+1:ℤ)≤tri (k+1) := by omega
    have tac : (k+1:ℤ)≤3*tetra (k+1) := by
      rw [common]
      nlinarith
    change (gap k v).1 ≤ (gap k v).2.1 ∧ 3 ≤ (gap k v).1 ∧
      (gap k v).1 ≤ 3 * (gap k v).2.2 ∧ ((gap k v).2.1=3 ∨ 6≤(gap k v).2.1)
    simp only [gap]
    have kb := mul_nonneg (show (0:ℤ)≤k by omega) b
    refine ⟨by linarith [mul_le_mul_of_nonneg_right triA na],by nlinarith,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_right tac na,
        mul_nonneg (show 0≤tri k by omega) b,mul_nonneg (show (0:ℤ)≤k-1 by omega) c]
    · by_cases e : k=2
      · rw [e]
        by_cases p : v.1=1
        · left; rw [p,(g.bounds.start p).1]; decide
        · right; norm_num [tri]; omega
      · obtain ⟨l,h⟩ : ∃ l, k=l+3 := ⟨k-3,by omega⟩
        have high : 6 ≤ tri (k+1) := by rw [h]; exact tri_grows l 4
        right; nlinarith

theorem low_line (f : Fixed x) (h : x.2.1=x.1-1 ∧ x.2.2=0 ∧ (x.1=1 ∨ 2∣x.1))
    (p : OnLine t x) : False := by
  obtain ⟨e,g,q⟩ := h
  have b := f.bounds.first
  have m : 3*t*(2-x.1)=x.1+1 := by
    unfold OnLine fan line at p
    rw [e,g] at p
    linarith
  by_cases u : x.1≤3
  · rcases (show x.1=1 ∨ x.1=2 by omega) with h|h <;> rw [h] at m <;> norm_num at m
    omega
  rcases (show t≤ -1 ∨ 0≤t by omega) with j|j
  · nlinarith
  · nlinarith

theorem third_line (f : Fixed x) (p : OnLine t (gap 3 x)) : False := by
  have e : 12*t*x.2.2=2*x.1-3*x.2.1 := by
    simp [OnLine,fan,line,gap,tetra,tri] at p
    linarith
  rcases f.alternatives with ⟨b,c,d⟩|⟨b,c,d,_⟩
  · rw [c,mul_zero] at e
    omega
  have s := f.bounds.strict
  rcases (show t≤ -1 ∨ 0≤t by omega) with j|j <;> nlinarith

private theorem coefficients (j : ℕ) :
    2*((j:ℤ)+5) ≤ tri (j+4+1) ∧
    0 < 5*((j:ℤ)+5) - 7*tri (j+4+1) + 6*tetra (j+4+1) ∧
    0 ≤ 6*tri (j+4)-7*((j:ℤ)+4) ∧
    (2*((j:ℤ)+5) = tri (j+4+1) → j=0) := by
  induction j with
  | zero => decide
  | succ j previous =>
    rw [show j+1+4=j+4+1 by omega,
      show tri (j+4+1+1) = tri (j+4+1)+(j+4+1:ℕ) by rfl,
      show tetra (j+4+1+1)=tetra (j+4+1)+tri (j+4+1) by rfl]
    push_cast
    omega

theorem far_line (f : Fixed x) (j : ℕ) (p : OnLine t (gap (j+4) x)) :
    t=0 ∧ Multiple 5 (gap (j+4) x) := by
  have h := f.bounds.first
  have b := f.bounds.middle
  have c := f.bounds.last
  obtain ⟨r,s,u,k⟩ := coefficients j
  have a : 0<x.1 := by omega
  have m := mul_le_mul_of_nonneg_right r a.le
  have n := mul_nonneg (by omega : (0:ℤ)≤j+4) b
  have l : line (gap (j+4) x) ≤ 0 := by
    simp only [line,gap]
    push_cast; linarith
  have g : 0 < 3*fan (gap (j+4) x)+line (gap (j+4) x) := by
    simp only [fan,line,gap]
    push_cast
    linarith [mul_pos s a,mul_nonneg u b,mul_nonneg (by omega : (0:ℤ)≤j+3) c]
  unfold OnLine at p
  have zero : t=0 := by
    rcases (show t=0 ∨ t≤ -1 ∨ 1≤t by omega) with e|e|e
    · exact e
    · nlinarith
    · nlinarith
  refine ⟨zero,?_⟩
  have l0 : line (gap (j+4) x)=0 := by rw [← p,zero]; ring
  simp only [line,gap] at l0
  push_cast at l0
  have j0 : j=0 := by
    apply k
    by_contra ne
    linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne r ne) a]
  subst j
  norm_num [tri] at l0
  have ha : x.1=1 := by
    rcases f.bounds.shape with q|q <;> omega
  obtain ⟨hb,hc⟩ := f.bounds.start ha
  rw [show x=(1,0,0) by exact Prod.ext ha (Prod.ext hb hc)]
  unfold Multiple; decide

end WordBases.Window.Head
