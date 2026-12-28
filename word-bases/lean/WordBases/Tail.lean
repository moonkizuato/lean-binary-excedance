module
public import WordBases.Prefix

/-! Exact classification of two equal-weight words on their last two columns. -/
@[expose] public section
namespace WordBases
namespace Tail
open SequenceProofs RisingRows

def last (x : ℕ) : ℤ := B x (wt x + 1)
def delta (x : ℕ) : ℤ :=
  (wt x:ℤ)*((wt x:ℤ)+1)*last x - 2*B x (wt x)

/-- The word 10 followed by n ones. -/
def bent (n : ℕ) : ℕ := 3*2^n-1

theorem last_pos (x : ℕ) : 0 < last x := Int.natCast_pos.mpr (Prefix.positive le_rfl)

theorem last_odd (x : ℕ) : last (2*x+1) = last x := by
  rw [last,wt_odd,B_odd,B_above (by omega : wt x+1 < wt x+1+1)]
  simp [last]

theorem last_even (x : ℕ) : last (2*x) = ((wt x:ℤ)+1)*last x := by
  simp only [last,wt_even,B_even,Nat.cast_add,Nat.cast_mul,Nat.cast_one]

theorem delta_odd (x : ℕ) : delta (2*x+1) = delta x := by
  rw [delta,last_odd,wt_odd,B_odd,Nat.add_sub_cancel,delta]
  unfold last
  push_cast
  ring

theorem delta_even (x : ℕ) :
    delta (2*x) = (wt x:ℤ)*delta x + (wt x:ℤ)*((wt x:ℤ)+1)*last x := by
  rw [delta,last_even,wt_even,B_even,delta]
  push_cast
  ring

private theorem relax (x : ℕ) : 0 ≤ delta x := by
  induction x using Nat.binaryRec with
  | zero => decide +kernel
  | bit b x ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,delta_even]
      have := last_pos x
      positivity
    | true => rw [Nat.bit_true,delta_odd]; exact ih

private theorem pure_succ (n : ℕ) : 2^(n+1)-1 = 2*(2^n-1)+1 := by
  rw [pow_succ]
  have := Nat.two_pow_pos n
  omega

private theorem bent_succ (n : ℕ) : bent (n+1) = 2*bent n+1 := by
  unfold bent
  rw [pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem pure_spec (n : ℕ) : last (2^n-1)=1 ∧ delta (2^n-1)=0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [pure_succ,last_odd,delta_odd]; exact ih

theorem bent_spec (n : ℕ) : wt (bent n) = n+1 ∧ last (bent n) = 2 ∧ delta (bent n) = 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [bent_succ,wt_odd,last_odd,delta_odd,ih.1]; exact ⟨rfl,ih.2⟩

theorem last_one_iff (x : ℕ) : last x = 1 ↔ x = 2^(wt x)-1 := by
  refine ⟨?_,fun e => (congrArg last e).trans (pure_spec _).1⟩
  induction x using Nat.binaryRec with
  | zero => intro; rfl
  | bit b x ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,last_even,wt_even]
      by_cases e : x=0
      · rw [e]; intro; rfl
      have h := Tags.wt_pos (Nat.pos_of_ne_zero e)
      have lo := mul_le_mul (show (2:ℤ) ≤ (wt x:ℤ)+1 by omega)
        (show 1 ≤ last x by have := last_pos x; omega) (by decide) (by positivity)
      omega
    | true =>
      rw [Nat.bit_true,last_odd,wt_odd,pure_succ]
      intro h
      exact congrArg (fun n : ℕ => 2*n+1) (ih h)

private theorem delta_two {x : ℕ} (h : delta x = 2) :
    ∃ n, wt x = n+1 ∧ x = bent n := by
  induction x using Nat.binaryRec with
  | zero => exact (by decide +kernel : delta 0 ≠ 2) h |>.elim
  | bit b x ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,delta_even] at h
      rcases (show wt x = 0 ∨ wt x = 1 ∨ 2 ≤ wt x by omega) with hw|hw|hw
      · simp [hw] at h
      · rw [hw] at h
        have hl := last_pos x
        have hh := relax x
        have eq := (last_one_iff x).mp (by norm_num at h; omega)
        rw [hw] at eq
        refine ⟨0,?_,?_⟩
        · rw [Nat.bit_false,wt_even,hw]
        · rw [eq]; rfl
      · have a : 0 ≤ (wt x:ℤ)*delta x := mul_nonneg (by positivity) (relax x)
        have lo := mul_le_mul
          (mul_le_mul (show (2:ℤ) ≤ wt x by omega) (show (3:ℤ) ≤ (wt x:ℤ)+1 by omega)
            (by decide) (by positivity))
          (show (1:ℤ) ≤ last x by have := last_pos x; omega) (by decide) (by positivity)
        omega
    | true =>
      rw [Nat.bit_true,delta_odd] at h
      obtain ⟨n,w,e⟩ := ih h
      exact ⟨n+1,by rw [Nat.bit_true,wt_odd,w],by rw [Nat.bit_true,bent_succ,e]⟩

private theorem first_zero (x : ℕ) : last x = 1 ∨ (2:ℤ) ∣ last x ∨
    ∃ d : ℤ, 2 < d ∧ d ∣ last x ∧ d ∣ delta x := by
  induction x using Nat.binaryRec with
  | zero => exact Or.inl (pure_spec 0).1
  | bit b x ih =>
    cases b with
    | true => rw [Nat.bit_true,last_odd,delta_odd]; exact ih
    | false =>
      rw [Nat.bit_false,last_even,delta_even]
      rcases ih with q|he|⟨d,hd,ha,hb⟩
      · have g := (last_one_iff x).mp q
        have u : delta x = 0 := (congrArg delta g).trans (pure_spec _).2
        rw [q,u,mul_zero,zero_add,mul_one,mul_one]
        rcases (show wt x=0 ∨ wt x=1 ∨ 2 ≤ wt x by omega) with h|h|h
        · left; omega
        · right; left; rw [h]; decide
        · exact Or.inr (Or.inr ⟨_,by omega,dvd_refl _,dvd_mul_left _ _⟩)
      · exact Or.inr (Or.inl (he.mul_left _))
      · exact Or.inr (Or.inr ⟨d,hd,ha.mul_left _,dvd_add (hb.mul_left _) (ha.mul_left _)⟩)

/-- The determinant of the last two block-count columns for equal weights. -/
def minor (x y : ℕ) := (B x (wt x):ℤ)*last y-last x*B y (wt y)

private theorem negated (x y : ℕ) : minor y x = -minor x y := by
  unfold minor
  ring

private theorem twice {x y : ℕ} (e : wt x = wt y) :
    2*minor x y = last x*delta y - delta x*last y := by
  unfold minor delta
  rw [e]
  ring

private theorem one_factor {x y : ℕ} (e : wt x = wt y) (unit : (minor x y)^2 = 1) :
    last x = 1 ∨ (2:ℤ) ∣ last x := by
  rcases first_zero x with h|h|⟨d,hd,ha,hb⟩
  · exact Or.inl h
  · exact Or.inr h
  have big : d ∣ 2*minor x y := by
    rw [twice e]
    exact dvd_sub (ha.mul_right _) (hb.mul_right _)
  have bad : d ∣ 2 := by
    have := big.mul_right (minor x y)
    rwa [mul_assoc,← sq,unit,mul_one] at this
  exact (hd.not_ge (Int.le_of_dvd (by decide) bad)).elim

private theorem has_pure {x y : ℕ} (e : wt x = wt y) (unit : (minor x y)^2 = 1) :
    last x = 1 ∨ last y = 1 := by
  rcases one_factor e unit with u|u
  · exact Or.inl u
  rcases one_factor e.symm (by rw [negated,neg_sq,unit]) with v|v
  · exact Or.inr v
  have d : (2:ℤ) ∣ minor x y := dvd_sub (v.mul_left _) (u.mul_right _)
  have d1 := d.mul_right (minor x y)
  rw [← sq,unit] at d1
  exact (by decide : ¬ (2:ℤ) ∣ 1) d1 |>.elim

private theorem pure_left {n x y : ℕ} (hx : wt x=n+1) (hy : wt y=n+1)
    (p : last x = 1) (unit : (minor x y)^2=1) : x=2^(n+1)-1 ∧ y=bent n := by
  have xp := (last_one_iff x).mp p
  have z : delta x = 0 := (congrArg delta xp).trans (pure_spec _).2
  have e := twice (hx.trans hy.symm)
  rw [p,z,one_mul,zero_mul,sub_zero] at e
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one,and_self,and_self] at unit
  have := relax y
  obtain ⟨k,hk,eq⟩ := delta_two (x:=y) (by omega)
  rw [show k=n by omega] at eq
  exact ⟨by rwa [hx] at xp,eq⟩

theorem pure_bent (n : ℕ) : minor (2^(n+1)-1) (bent n) = 1 := by
  have e := twice ((wt_mersenne (n+1)).trans (bent_spec n).1.symm)
  rw [(pure_spec _).1,(pure_spec _).2,(bent_spec n).2.2] at e
  omega

/-- Only the pure word and 10 followed by n ones work, in either order. -/
theorem minor_iff {n x y : ℕ} (hx : wt x=n+1) (hy : wt y=n+1) :
    (minor x y)^2=1 ↔
      (x=2^(n+1)-1 ∧ y=bent n) ∨ (y=2^(n+1)-1 ∧ x=bent n) := by
  constructor
  · intro unit
    rcases has_pure (hx.trans hy.symm) unit with p|p
    · exact Or.inl (pure_left hx hy p unit)
    · exact Or.inr (pure_left hy hx p (by rw [negated,neg_sq,unit]))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [pure_bent,one_pow]
    · rw [negated,pure_bent]; decide

end Tail
end WordBases
