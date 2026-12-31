module
public import WordBases.FoldOrbitPhase

/-! Two unbounded families of lengths distinguish the actual switch from its leading approximation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem nominal_inverse (g : startN ≤ n) :
    (1/nominal n)^2=4/27*((n:ℝ)-1) := by
  have p := (nominal_spec g).1.pos
  have e := (nominal_spec g).2.2.1
  unfold scaled at e
  field_simp
  linarith only [e]

def quiet (k : ℕ) := 243*k^2+1
def active (k : ℕ) := 243*k^2-18*k+1
def quietGap (k : ℕ) := 81*k^2-4*k
def activeGap (k : ℕ) := 81*k^2-10*k

theorem sizes (p : 1667 ≤ k) :
    startN ≤ active k ∧ k < active k ∧ active k < quiet k := by
  have a : 18*k ≤ 243*k^2 := by nlinarith only [p]
  have b : 675000000+18*k ≤ 243*k^2 := by nlinarith only [p]
  have c : k+18*k ≤ 243*k^2 := by nlinarith only [p]
  unfold active quiet startN
  omega

theorem quiet_choice (p : 1667 ≤ k) :
    index (quiet k) (threshold (quiet k) 2)=quietGap k ∧
    index (quiet k) (nominal (quiet k))=quietGap k ∧ (early (quiet k)).ncard=0 := by
  obtain ⟨d,_,e⟩ := sizes p
  have h := d.trans e.le
  have i := nominal_inverse h
  have r := reciprocal (nominal_spec h).1
  have f : (quiet k:ℝ)=243*(k:ℝ)^2+1 := by unfold quiet;push_cast;rfl
  have a : 4*k ≤ 81*k^2 := by nlinarith only [p]
  have t : (quietGap k:ℝ)=81*(k:ℝ)^2-4*k := by
    rw [quietGap,Nat.cast_sub a]
    push_cast
    rfl
  have v : 1/nominal (quiet k)=6*k := by
    rw [f] at i
    apply (pow_left_inj₀ (by linarith only [r] : 0 ≤ 1/nominal (quiet k))
      (by positivity : 0 ≤ 6*(k:ℝ)) (by decide : 2 ≠ 0)).mp
    linarith only [i]
  have b : phase (quiet k)-quietGap k= -(1/54) := by
    unfold phase axis
    rw [f,t,show (2:ℝ)/nominal (quiet k)=2*(1/nominal (quiet k)) by ring,v]
    ring
  exact early_absent h (by linarith only [b]) (by linarith only [b])

theorem active_bracket (p : 1667 ≤ k) :
    6*(k:ℝ)-1/4 < 1/nominal (active k) ∧ 1/nominal (active k) < 6*(k:ℝ)-1/5 := by
  have h := (sizes p).1
  have i := nominal_inverse h
  have r := reciprocal (nominal_spec h).1
  have a : 18*k ≤ 243*k^2 := by nlinarith only [p]
  have f : (active k:ℝ)=243*(k:ℝ)^2-18*k+1 := by
    rw [active,Nat.cast_add,Nat.cast_sub a]
    push_cast
    rfl
  rw [f] at i
  have t : (1667:ℝ) ≤ k := by exact_mod_cast p
  constructor <;> nlinarith only [r,i,t]

theorem active_choice (p : 1667 ≤ k) :
    index (active k) (threshold (active k) 2)=activeGap k ∧
    index (active k) (nominal (active k))=activeGap k+1 ∧ (early (active k)).ncard=1 := by
  have h := (sizes p).1
  obtain ⟨l,r⟩ := active_bracket p
  have a : 18*k ≤ 243*k^2 := by nlinarith only [p]
  have b : 10*k ≤ 81*k^2 := by nlinarith only [p]
  have f : (active k:ℝ)=243*(k:ℝ)^2-18*k+1 := by
    rw [active,Nat.cast_add,Nat.cast_sub a]
    push_cast
    rfl
  have t : (activeGap k:ℝ)=81*(k:ℝ)^2-10*k := by
    rw [activeGap,Nat.cast_sub b]
    push_cast
    rfl
  have d := (nominal_spec h).1.low
  apply early_sufficient h
  all_goals
    unfold phase axis
    rw [f,t,show (2:ℝ)/nominal (active k)=2*(1/nominal (active k)) by ring]
    linarith only [l,r,d]

theorem both_behaviors (m : ℕ) :
    ∃ i j, m < i ∧ startN ≤ i ∧ i < j ∧ (early i).ncard=1 ∧ (early j).ncard=0 := by
  let k := max 1667 m
  have d : 1667 ≤ k := le_max_left ..
  obtain ⟨a,b,c⟩ := sizes d
  exact ⟨active k,quiet k,(le_max_right ..).trans_lt b,a,c,(active_choice d).2.2,
    (quiet_choice d).2.2⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
