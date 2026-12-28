module
public import WordBases.GapHeights

/-! The two rows perpendicular to the primitive normal (-a,3,-3t)
are constrained by their last zero. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {x : Row} {n : ℕ} {a t : ℤ}

def Plane (a t : ℤ) (v : Row) :=
  3*v.2.1 = a*v.1 + 3*t*v.2.2

private theorem positive_plane (f : Fixed x) (p : Plane a t x)
    (hi : a≤2) (h : x.1 ≤ x.2.1) : 1≤t := by
  by_contra ht
  have b := mul_le_mul_of_nonneg_right hi (show 0≤x.1 by linarith [f.bounds.first])
  have d := mul_nonpos_of_nonpos_of_nonneg (show 3*t≤0 by omega) f.bounds.last
  unfold Plane at p
  linarith [f.bounds.first]

private theorem late_coefs (i : ℕ) :
    tri (i+4+1) ≤ tetra (i+4+1) ∧ (i+4:ℤ) ≤ tri (i+4) ∧
    (i+4+1:ℤ) ≤ tri (i+4+1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show i+1+4=i+4+1 by omega,
        show tri (i+4+1+1)=tri (i+4+1)+(i+4+1:ℕ) by rfl,
        show tetra (i+4+1+1)=tetra (i+4+1)+tri (i+4+1) by rfl]
    push_cast
    omega

private theorem late (f : Fixed x) (i : ℕ) :
    (gap (i+4) x).1 ≤ (gap (i+4) x).2.1 ∧
    (gap (i+4) x).2.1 ≤ (gap (i+4) x).2.2 := by
  obtain ⟨c₁,c₂,c₃⟩ := late_coefs i
  have r : 0≤x.1 := by linarith [f.bounds.first]
  have s := f.bounds.middle
  have u := f.bounds.last
  simp only [gap]
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_right c₃ r,
      mul_nonneg (by omega : 0≤(i+4:ℤ)) s]
  · linarith [mul_le_mul_of_nonneg_right c₁ r,mul_le_mul_of_nonneg_right c₂ s,
      mul_nonneg (by omega : 0≤(i+4:ℤ)-1) u]

private theorem third (f : Fixed x) (lo : 1≤a) (hi : a≤2)
    (p : Plane a t (gap 3 x)) : t=1 ∧ 3 ∣ (gap 3 x).2.1 := by
  have u := f.bounds.first
  have v := f.bounds.middle
  have w := f.bounds.last
  have g := Fixed.next 1 f
  have h := positive_plane g p hi (by simp [gap,tri]; linarith)
  refine ⟨?_,by simp [gap,tri]; omega⟩
  by_contra ne
  have l := mul_le_mul_of_nonneg_right lo (show 0≤(gap 3 x).1 by linarith [g.bounds.first])
  have q := mul_le_mul_of_nonneg_right (show 6≤3*t by omega) g.bounds.last
  simp [Plane,gap,tetra,tri] at p l q
  linarith

private theorem second_plane (w : wt n=2) (lo : 1≤a) (hi : a≤2)
    (p : Plane a t (gap 2 (lead 2 n))) :
    (t=1 ∧ 3 ∣ (gap 2 (lead 2 n)).2.1) ∨ (t=2 ∧ a=1 ∧ Early (2*n)) := by
  have f := fixed_lead n
  rw [w] at f
  have inv := two_invariant w
  generalize e : lead 2 n=x at f p inv ⊢
  have u := f.bounds.first
  have v := f.bounds.middle
  have r := f.bounds.last
  have g := Fixed.next 0 f
  have h := positive_plane g p hi (by simp [gap,tri]; linarith)
  have s : 1≤(gap 2 x).2.2 := by simp [gap,tetra,tri]; linarith
  rcases (show t=1 ∨ t=2 ∨ 3≤t by omega) with rfl|rfl|big
  · left
    refine ⟨rfl,?_⟩
    simp [Plane,gap,tri,tetra] at p
    have o : x.1=1 := by
      rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> linarith
    have h0 := f.bounds.start o
    simp [gap,tri,h0.1,o]
  · right
    simp [Plane,gap,tri,tetra] at p
    have l := mul_le_mul_of_nonneg_right lo (show 0≤x.1 by omega)
    have e1 : a=1 := by
      by_contra ha
      rw [show a=2 by omega] at p
      linarith
    refine ⟨rfl,e1,early_of_zero w ?_⟩
    rw [e]
    linarith
  · have l := mul_le_mul_of_nonneg_right lo (show 0≤(gap 2 x).1 by linarith [g.bounds.first])
    have q := mul_le_mul_of_nonneg_right (show 9≤3*t by omega) g.bounds.last
    simp [Plane,gap,tetra,tri] at p l q
    linarith

theorem plane_options (lo : 1≤a) (hi : a≤2) (p : Plane a t (lead (wt n) n)) :
    (t=1 ∧ 3 ∣ (lead (wt n) n).2.1) ∨ (t=2 ∧ a=1 ∧ Early n) := by
  induction n using Nat.binaryRec with
  | zero =>
    change Plane a t (1,0,0) at p
    simp [Plane] at p
    omega
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,lead_one le_rfl] at p ⊢
      exact (ih p).imp_right fun ⟨u,v,c⟩ => ⟨u,v,c.more⟩
    | false =>
      rw [Nat.bit_false,wt_even] at p ⊢
      by_cases e : n=0
      · subst n
        simpa using ih (by simpa using p)
      have w := wt_positive e
      by_cases one : wt n=1
      · have L : wt (2*n)=1 := by rw [wt_even,one]
        obtain ⟨u,_,_⟩ := one_only L
        rw [one,u] at p
        simp only [Plane,mul_zero,add_zero] at p
        rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> omega
      rw [lead_zero _ w] at p ⊢
      have f := fixed_lead n
      rcases (show wt n=2 ∨ wt n=3 ∨ ∃ i, wt n=i+4 by
        by_cases ge : 4≤wt n
        · exact .inr (.inr ⟨wt n-4,by omega⟩)
        omega) with h|h|⟨i,h⟩
      · rw [h] at p ⊢
        exact second_plane h lo hi p
      · rw [h] at f p ⊢
        exact .inl (third f lo hi p)
      · rw [h] at f p
        obtain ⟨l,r⟩ := late f i
        have g : Fixed (gap (i+4) (lead (i+4) n)) := Fixed.next (i+2) f
        have t1 := positive_plane g p hi l
        have b := mul_le_mul_of_nonneg_right lo (show 0≤_ by exact le_trans (by decide : (0:ℤ)≤1) g.bounds.first)
        have c := mul_le_mul_of_nonneg_right (show 3≤3*t by omega) g.bounds.last
        unfold Plane at p
        exfalso
        linarith [g.bounds.first]

end WordBases.Window.Head
