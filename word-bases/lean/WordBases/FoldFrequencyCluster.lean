module
public import WordBases.FoldFrequencyFill

/-! Characterization of the limit points even when both kinds of neighboring length must approach them together. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def PairedLimit (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ startN ≤ n ∧
    (early n).ncard=0 ∧ (early (n+1)).ncard=1 ∧
    |normalized n-x| < ε ∧ |normalized (n+1)-x| < ε

def LimitValue (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ startN ≤ n ∧ |normalized n-x| < ε

theorem paired (a : 35 ≤ x) (b : x ≤ 57) : PairedLimit x := by
  let y := (x-35)/22
  have l : 0 ≤ y := by unfold y;linarith only [a]
  have r : y ≤ 1 := by unfold y;linarith only [b]
  have w : 35+22*y=x := by unfold y;ring
  intro ε p B
  obtain ⟨M,t,g⟩ := radius_grows (470/ε)
  let k := max 20001 (max B M)
  have e : 20001 ≤ k := le_max_left ..
  obtain ⟨n,h,q,_,s,v,u,z⟩ := fill_cell e l r
  rw [w] at u z
  have i : k ≤ n := by
    have m := (cell_square h (congrArg (·+1) q)).1
    nlinarith only [m,Nat.zero_le k]
  have o : max B M ≤ n := le_trans (le_max_right ..) i
  have j : ∀ m, M ≤ m → 470/radius m < ε := by
    intro m f
    rw [div_lt_iff₀ (radius_spec (t.trans f)).1,mul_comm]
    exact (div_lt_iff₀ p).mp (g m f)
  exact ⟨n,by omega,h,s,v,u.trans_lt (j n (by omega)),z.trans_lt (j _ (by omega))⟩

theorem pair_limit (p : PairedLimit x) : LimitValue x := by
  intro ε h B
  obtain ⟨n,a,b,_,_,t,_⟩ := p ε h B
  exact ⟨n,a,b,t⟩

theorem in_interval (p : LimitValue x) : 35 ≤ x ∧ x ≤ 57 := by
  have f : ∀ ε : ℝ, 0 < ε → 35-2*ε < x ∧ x < 57+2*ε := by
    intro ε h
    obtain ⟨N,_,t⟩ := radius_grows (415/ε)
    obtain ⟨n,g,a,q⟩ := p ε h N
    obtain ⟨l,r⟩ := normalized_window a
    have s := (radius_spec a).1
    have w : 415/radius n < ε := by
      rw [div_lt_iff₀ s,mul_comm]
      exact (div_lt_iff₀ h).mp (t n g)
    have b : 74/radius n ≤ 415/radius n := div_le_div_of_nonneg_right (by norm_num) s.le
    rw [abs_lt] at q
    constructor <;> linarith only [q.1,q.2,l,r,w,b]
  constructor
  · by_contra! h
    have t := (f ((35-x)/2) (by linarith only [h])).1
    linarith only [t]
  by_contra! h
  have t := (f ((x-57)/2) (by linarith only [h])).2
  linarith only [t]

theorem limit_set (x : ℝ) :
    (LimitValue x ↔ 35 ≤ x ∧ x ≤ 57) ∧ (PairedLimit x ↔ 35 ≤ x ∧ x ≤ 57) := by
  exact ⟨⟨in_interval,fun t => pair_limit (paired t.1 t.2)⟩,
    ⟨fun p => in_interval (pair_limit p),fun t => paired t.1 t.2⟩⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
