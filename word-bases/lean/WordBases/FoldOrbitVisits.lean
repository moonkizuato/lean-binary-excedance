module
public import WordBases.FoldOrbitSchedule

/-! Every gap between the endpoint bounds is attained as a unique optimum, even if one or both endpoint weights are ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def gaps (n : ℕ) (x y : ℝ) := Ioc ⌊cut n x⌋₊ ⌈cut n y⌉₊

def visits (n : ℕ) (x y : ℝ) :=
  {ls | ∃ z, x < z ∧ z < y ∧ Best n z ls}

def alone (n : ℕ) (x y : ℝ) :=
  {ls | ∃ z, x < z ∧ z < y ∧ ∀ ys, Best n z ys ↔ ys=ls}

theorem in_gaps (p : Zone n x) (q : Zone n y) :
    a ∈ gaps n x y ↔ cut n x < (a:ℝ) ∧ (a:ℝ) < cut n y+1 := by
  rw [gaps,mem_Ioc,Nat.floor_lt (cut_pos p).le]
  apply and_congr_right
  intro _
  constructor
  · intro l
    exact (Nat.cast_le.mpr l).trans_lt (Nat.ceil_lt_add_one (cut_pos q).le)
  intro k
  by_contra! d
  have r : (⌈cut n y⌉₊:ℝ)+1 ≤ a := by exact_mod_cast d
  linarith only [k,r,Nat.le_ceil (cut n y)]

theorem visit_gap (p : Zone n x) (q : Zone n y) (l : x < z) (r : z < y)
    (k : Pick n z a) : a ∈ gaps n x y := by
  have h := between p q l.le r.le
  apply (in_gaps p q).mpr
  exact ⟨(cut_strict p h l).trans_le k.1,
    k.2.trans_lt (add_lt_add_left (cut_strict h q r) 1)⟩

theorem sole_visit (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y)
    (k : a ∈ gaps n x y) : option n a ∈ alone n x y := by
  obtain ⟨l,r⟩ := (in_gaps p q).mp k
  have t : max (cut n x) ((a:ℝ)-1) < min (cut n y) (a:ℝ) :=
    max_lt (lt_min (cut_strict p q e) l)
      (lt_min (by linarith only [r]) (by linarith))
  obtain ⟨u,s,d⟩ := exists_between t
  obtain ⟨c,h⟩ := max_lt_iff.mp s
  obtain ⟨j,b⟩ := lt_min_iff.mp d
  obtain ⟨z,i,v,w⟩ := cut_between p q e c j
  have m := between p q i.le v.le
  exact ⟨z,i,v,fun _ => one m (after p m g i) (w.trans_lt b) (by linarith only [h,w])⟩

theorem visit_bij (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    Set.BijOn (option n) ↑(gaps n x y) (visits n x y) := by
  constructor
  · intro a h
    obtain ⟨z,l,r,v⟩ := sole_visit p q g e h
    exact ⟨z,l,r,(v _).mpr rfl⟩
  refine ⟨fun _ _ _ _ f => option_inj n f,?_⟩
  rintro ls ⟨z,l,r,v⟩
  have t := between p q l.le r.le
  obtain ⟨a,i,w⟩ := (best t (after p t g l)).mp v
  exact ⟨a,visit_gap p q l r i,w.symm⟩

theorem visits_alone (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    visits n x y=alone n x y := by
  ext ls
  constructor
  · intro a
    obtain ⟨b,h,rfl⟩ := (visit_bij p q g e).2.2 a
    exact sole_visit p q g e h
  rintro ⟨z,l,r,v⟩
  exact ⟨z,l,r,(v _).mpr rfl⟩

theorem visit_count (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    (visits n x y).ncard=(changes n x y).ncard+1 := by
  have t : ⌊cut n x⌋₊ < ⌈cut n y⌉₊ := by
    rw [Nat.lt_ceil]
    exact (Nat.floor_le (cut_pos p).le).trans_lt (cut_strict p q e)
  rw [← (visit_bij p q g e).ncard_eq,Set.ncard_coe_finset,gaps,Nat.card_Ioc,
    change_count p q g e]
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
