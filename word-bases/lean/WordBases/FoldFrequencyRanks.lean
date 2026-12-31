module
public import WordBases.FoldFrequencyDensity

/-! Two rank bounds convert pointwise estimates into a uniform bound for a distribution function. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def number (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) := ((Ioc a b).filter P).card
def error (P : ℕ → Prop) [DecidablePred P] (x : ℝ) (a b : ℕ) :=
  |(number P a b:ℝ)-x*((b-a:ℕ):ℝ)|

variable {P : ℕ → Prop} [DecidablePred P]

theorem at_most (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : number P a b ≤ b-a :=
  (card_filter_le _ _).trans (Nat.card_Ioc a b).le

theorem forward (p : 0 ≤ x)
    (h : ∀ n : ℕ, a < n → n ≤ b → P n → ((n-a:ℕ):ℝ) ≤ x) :
    (number P a b:ℝ) ≤ x := by
  have t : (Ioc a b).filter P ⊆ Ioc a (a+⌊x⌋₊) := by
    intro n q
    obtain ⟨u,r⟩ := mem_filter.mp q
    obtain ⟨l,w⟩ := mem_Ioc.mp u
    have := Nat.le_floor (h n l w r)
    exact mem_Ioc.mpr ⟨l,by omega⟩
  have e := card_le_card t
  rw [Nat.card_Ioc] at e
  have v : number P a b ≤ ⌊x⌋₊ := by unfold number;omega
  exact (Nat.cast_le.mpr v).trans (Nat.floor_le p)

theorem backward (p : 0 ≤ x)
    (h : ∀ n : ℕ, a < n → n ≤ b → P n → ((b+1-n:ℕ):ℝ) ≤ x) :
    (number P a b:ℝ) ≤ x := by
  have t : (Ioc a b).filter P ⊆ Ioc (b-⌊x⌋₊) b := by
    intro n q
    obtain ⟨u,r⟩ := mem_filter.mp q
    obtain ⟨l,w⟩ := mem_Ioc.mp u
    have := Nat.le_floor (h n l w r)
    exact mem_Ioc.mpr ⟨by omega,w⟩
  have e := card_le_card t
  rw [Nat.card_Ioc] at e
  have v : number P a b ≤ ⌊x⌋₊ := by unfold number;omega
  exact (Nat.cast_le.mpr v).trans (Nat.floor_le p)

theorem combine (u : (number P a b:ℝ) ≤ x*((b-a:ℕ):ℝ)+C)
    (v : (number (fun n => ¬P n) a b:ℝ) ≤ (1-x)*((b-a:ℕ):ℝ)+C) :
    error P x a b ≤ C := by
  have t : number P a b+number (fun n => ¬P n) a b=b-a :=
    (card_filter_add_card_filter_not P).trans (Nat.card_Ioc _ _)
  have e : (number P a b:ℝ)+number (fun n => ¬P n) a b=((b-a:ℕ):ℝ) := by exact_mod_cast t
  unfold error
  rw [abs_le]
  constructor <;> linarith only [u,v,e]

theorem trivial_error (l : 0 ≤ x) (r : x ≤ 1) (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    error P x a b ≤ ((b-a:ℕ):ℝ) := by
  apply combine
  · have t : (number P a b:ℝ) ≤ ((b-a:ℕ):ℝ) := by exact_mod_cast at_most P a b
    exact t.trans (le_add_of_nonneg_left (mul_nonneg l (Nat.cast_nonneg _)))
  have t : (number (fun n => ¬P n) a b:ℝ) ≤ ((b-a:ℕ):ℝ) := by
    exact_mod_cast at_most (fun n => ¬P n) a b
  exact t.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr r) (Nat.cast_nonneg _)))

theorem split_number (P : ℕ → Prop) [DecidablePred P] (p : a ≤ b) (q : b ≤ c) :
    number P a c=number P a b+number P b c := by
  unfold number
  rw [← Ioc_union_Ioc_eq_Ioc p q,filter_union,card_union_of_disjoint]
  exact disjoint_filter_filter (Ioc_disjoint_Ioc.mpr (by omega))

theorem split_error (P : ℕ → Prop) [DecidablePred P] (x : ℝ) (p : a ≤ b) (q : b ≤ c) :
    error P x a c ≤ error P x a b+error P x b c := by
  have h : c-a=(b-a)+(c-b) := by omega
  unfold error
  rw [split_number P p q,h,Nat.cast_add,Nat.cast_add,mul_add,add_sub_add_comm]
  exact abs_add_le _ _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
