module
public import WordBases.FoldQuartetTest

/-! The main conclusions and an exact example at the sufficient length. No vector of that length is enumerated. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem center_eq (h : Zone n z) (l : rate z a ≤ mid n z)
    (u : mid n z < rate z a+z^2) : center n z=a := by
  obtain ⟨f,g⟩ := center_bracket h
  rcases lt_trichotomy (center n z) a with t|t|t
  · have k := rate_le h.pos (show center n z+1 ≤ a by omega)
    rw [next_rate] at k
    linarith only [k,l,g]
  · exact t
  have k := rate_le h.pos (show a+1 ≤ center n z by omega)
  rw [next_rate] at k
  linarith only [k,u,f]

theorem unique_upper (h : Zone n z) (k : Only n z 3)
    (v : 0 < jumpTest z (center n z) (gapSize n (center n z))) :
    ∀ ls : List ℕ, ls.length=n → (mass z ls=peak z n ↔ ls=option n (center n z+1)) := by
  have p := four_value h (k.wins h.pos)
  have d := (right_gap h).mpr v.le
  intro ls g
  constructor
  · intro w
    obtain ⟨a,e,q,t⟩ := four_exact h g (k ls g w) w
    rcases e with rfl|rfl
    · exact (v.not_ge ((left_gap h).mp (t.symm.trans p))).elim
    exact q
  intro e
  exact (classify h g).mpr (Or.inr ⟨_,Or.inr rfl,e,d.trans (p.symm.trans (maximum h))⟩)

theorem example_long :
    ∀ ls : List ℕ, ls.length=675000001 →
      (mass (1/10000) ls=peak (1/10000) 675000001 ↔
        ls=word 224993334 225013332 224993334) := by
  have c : Zone 675000001 (1/10000) := by
    constructor <;> norm_num [scaled]
  have p := c.upper_only (by norm_num [junction_two,scaled])
  have g : center 675000001 (1/10000)=224993333 :=
    center_eq c (by norm_num [mid,rate,scaled]) (by norm_num [mid,rate,scaled])
  have v := unique_upper c p (by rw [g];norm_num [jumpTest,gapSize])
  rw [g] at v
  exact v

theorem window (h : Zone n z) :
    peak z n=z^2*max (splitValue z n) (four n z) ∧
      ∀ ls : List ℕ, ls.length=n → (mass z ls=peak z n ↔ ListOfWinners n z ls) := by
  refine ⟨?_,fun _ => classify h⟩
  change peak z n=z^2*top n z
  rw [← maximum h,mul_div_cancel₀ _ (pow_pos h.pos 2).ne']

theorem second_switch (h : startN ≤ n) :
    Segment n 2 ∧ Zone n (threshold n 2) ∧
    splitValue (threshold n 2) n=four n (threshold n 2) ∧
    Only n (probe n 2 2) 3 ∧
    |travel n 2-(2+11/9*refWt n 2-1520/729*refWt n 2^2)| ≤ 20*refWt n 2^3 := by
  obtain ⟨s,c,_⟩ := second h
  exact ⟨segment h,c,(tie c).mp s,(critical h).1,second_series h⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
