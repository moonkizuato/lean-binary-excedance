module
public import WordBases.FoldOrbitDelay

/-! An exact endpoint index rule and rational margins around the limiting interval of width sixteen eighty-firsts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def phase (n : ℕ) := axis n (nominal n)-19/54

theorem phase_nominal (h : startN ≤ n) :
    phase n-9/100*nominal n < cut n (nominal n) ∧ cut n (nominal n) < phase n := by
  unfold phase cut
  constructor <;> linarith only [(nominal_offset h).1,(nominal_offset h).2]

theorem phase_actual (h : startN ≤ n) :
    phase n-16/81-nominal n < cut n (threshold n 2) ∧
    cut n (threshold n 2) < phase n-16/81 := by
  obtain ⟨l,r⟩ := phase_nominal h
  obtain ⟨u,v⟩ := delay_bounds h
  constructor <;> linarith only [l,r,u,v,(nominal_spec h).1.pos]

theorem early_count (h : startN ≤ n) :
    index n (nominal n)=index n (threshold n 2)+(early n).ncard := by
  obtain ⟨p,_,_,f⟩ := nominal_spec h
  obtain ⟨s,t,_⟩ := second h
  have k : ⌊cut n (threshold n 2)⌋₊ < ⌈cut n (threshold n 2)⌉₊ :=
    Nat.lt_ceil.mpr (lt_of_le_of_ne (Nat.floor_le (cut_pos t).le)
      (separate t ((tie t).mp s).symm _).symm)
  have l := Nat.ceil_le_floor_add_one (cut n (threshold n 2))
  have r := Nat.ceil_mono (cut_strict t p f).le
  unfold index early
  rw [change_count t p s.right f]
  omega

theorem early_iff (h : startN ≤ n) :
    (early n).ncard=1 ↔ cut n (threshold n 2) < (index n (threshold n 2):ℝ) ∧
      (index n (threshold n 2):ℝ) < cut n (nominal n) := by
  obtain ⟨s,t,_⟩ := second h
  have u := early_count h
  have r := at_most_one h
  have l : cut n (threshold n 2) < (index n (threshold n 2):ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil _) (separate t ((tie t).mp s).symm _)
  rw [and_iff_right l,← Nat.lt_ceil]
  change _ ↔ _ < index n (nominal n)
  omega

theorem early_necessary (g : startN ≤ n) (w : (early n).ncard=1) :
    ∃ a : ℕ, 0 < phase n-a ∧ phase n-a < 16/81+nominal n := by
  obtain ⟨l,r⟩ := (early_iff g).mp w
  exact ⟨index n (threshold n 2),by linarith only [r,(phase_nominal g).2],
    by linarith only [l,(phase_actual g).1]⟩

theorem index_eq (l : cut n z ≤ (a:ℝ)) (r : (a:ℝ) < cut n z+1) :
    index n z=a := by
  refine le_antisymm (Nat.ceil_le.mpr l) ?_
  by_contra! k
  have p : (index n z:ℝ)+1 ≤ a := by exact_mod_cast k
  have t : cut n z ≤ (index n z:ℝ) := Nat.le_ceil _
  linarith only [p,r,t]

theorem early_sufficient (g : startN ≤ n)
    (l : nominal n ≤ phase n-a) (r : phase n-a ≤ 16/81) :
    index n (threshold n 2)=a ∧ index n (nominal n)=a+1 ∧ (early n).ncard=1 := by
  obtain ⟨u,v⟩ := phase_actual g
  obtain ⟨p,q⟩ := phase_nominal g
  have b := (nominal_spec g).1.pos
  have e : index n (threshold n 2)=a :=
    index_eq (by linarith only [v,r]) (by linarith only [u,l])
  have t : (early n).ncard=1 := by
    rw [early_iff g,e]
    constructor <;> linarith only [v,r,p,l,b]
  exact ⟨e,by rw [early_count g,e,t],t⟩

theorem early_absent (g : startN ≤ n)
    (l : -1/2 ≤ phase n-a) (r : phase n-a ≤ 0) :
    index n (threshold n 2)=a ∧ index n (nominal n)=a ∧ (early n).ncard=0 := by
  obtain ⟨u,v⟩ := phase_actual g
  obtain ⟨p,q⟩ := phase_nominal g
  have b := (nominal_spec g).1.low
  have e : index n (threshold n 2)=a :=
    index_eq (by linarith only [v,r]) (by linarith only [u,l,b])
  have k : index n (nominal n)=a :=
    index_eq (by linarith only [q,r]) (by linarith only [p,l,b])
  have d := early_count g
  exact ⟨e,k,by omega⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
