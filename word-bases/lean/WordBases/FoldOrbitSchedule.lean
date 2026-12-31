module
public import WordBases.FoldOrbitCount
public import WordBases.FoldOrbitRange

/-! Integer labels give an order-preserving bijection with weights carrying two distinct maximizers. Both endpoints are excluded. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def changes (n : ℕ) (x y : ℝ) := {z | x < z ∧ z < y ∧ Multiple n z}

def labels (n : ℕ) (x y : ℝ) := Ioo ⌊cut n x⌋₊ ⌈cut n y⌉₊

def label (n : ℕ) (z : ℝ) := ⌊cut n z⌋₊

theorem in_labels (p : Zone n x) :
    a ∈ labels n x y ↔ cut n x < (a:ℝ) ∧ (a:ℝ) < cut n y := by
  rw [labels,mem_Ioo,Nat.floor_lt (cut_pos p).le,Nat.lt_ceil]

theorem at_change (p : Zone n x) (q : Zone n y) (g : Wins n x 3)
    (l : x < z) (r : z < y) : Multiple n z ↔ ∃ a : ℕ, cut n z=(a:ℝ) := by
  have h := between p q l.le r.le
  exact multiple h (after p h g l)

theorem label_exact (p : Zone n x) (q : Zone n y) (g : Wins n x 3)
    (f : z ∈ changes n x y) : cut n z=(label n z:ℝ) := by
  obtain ⟨l,r,e⟩ := f
  obtain ⟨i,k⟩ := (at_change p q g l r).mp e
  rw [label,k,Nat.floor_natCast]

theorem label_bij (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    Set.BijOn (label n) (changes n x y) ↑(labels n x y) := by
  have within {u : ℝ} (f : u ∈ changes n x y) := between p q f.1.le f.2.1.le
  constructor
  · intro z f
    apply (in_labels p).mpr
    rw [← label_exact p q g f]
    exact ⟨cut_strict p (within f) f.1,cut_strict (within f) q f.2.1⟩
  constructor
  · intro u i v j h
    exact cut_inj (within i) (within j)
      (by rw [label_exact p q g i,label_exact p q g j,h])
  intro a h
  obtain ⟨l,r⟩ := (in_labels p).mp h
  obtain ⟨z,b,c,w⟩ := cut_between p q e l r
  refine ⟨z,⟨b,c,(at_change p q g b c).mpr ⟨a,w⟩⟩,?_⟩
  rw [label,w,Nat.floor_natCast]

theorem change_count (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    (changes n x y).ncard=⌈cut n y⌉₊-⌊cut n x⌋₊-1 := by
  rw [(label_bij p q g e).ncard_eq,Set.ncard_coe_finset,labels,Nat.card_Ioo]

theorem finite_changes (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    (changes n x y).Finite :=
  (labels n x y).finite_toSet.of_injOn (label_bij p q g e).1 (label_bij p q g e).2.1

theorem ordered (p : Zone n x) (q : Zone n y) (g : Wins n x 3)
    (i : u ∈ changes n x y) (j : v ∈ changes n x y) :
    u < v ↔ label n u < label n v := by
  have a := between p q i.1.le i.2.1.le
  have b := between p q j.1.le j.2.1.le
  rw [← Nat.cast_lt (α := ℝ),← label_exact p q g i,← label_exact p q g j]
  exact ⟨cut_strict a b,cut_order a b⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
