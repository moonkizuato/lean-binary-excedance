module
public import WordBases.FoldOrbitSupport

/-! Exact global multiplicities at the second support switch and at each subsequent gap switch in the window. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem second_count (h : startN ≤ n) :
    {ls | Best n (threshold n 2) ls}.ncard = if n%2=1 then 2 else 3 := by
  let i := SparseEnds.lower n
  let j := higher n
  obtain ⟨d,t⟩ := second_winners h
  have s : {ls | Best n (threshold n 2) ls} =
      insert (atSecond n) ({challenger i j,challenger j i} : Set (List ℕ)) := by
    ext ls
    rw [Set.mem_ofPred_eq,t,Three,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact or_comm
  have r : atSecond n ∉ ({challenger i j,challenger j i} : Set (List ℕ)) := by
    intro f
    have l : Three n (atSecond n) := by
      simpa only [Three,i,j,Set.mem_insert_iff,Set.mem_singleton_iff] using f
    have p := long h
    have g := (triple_data (show 3 ≤ n by omega) l).2
    omega
  rw [s,Set.ncard_insert_of_notMem r]
  have g := long h
  split
  · have e : i=j := by unfold i j SparseEnds.lower higher;omega
    rw [e,Set.pair_eq_singleton,Set.ncard_singleton]
  have e : j=i+1 := by unfold i j SparseEnds.lower higher;omega
  rw [e,Set.ncard_pair (mirror_ne i)]

theorem gap_count (h : Zone n z) (p : Only n z 3) (e : cut n z=(a:ℝ)) :
    {ls | Best n z ls}.ncard=2 := by
  have t : {ls | Best n z ls}=({option n a,option n (a+1)} : Set (List ℕ)) := by
    ext ls
    rw [Set.mem_ofPred_eq,two h p e,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [t]
  exact Set.ncard_pair (fun f => (Nat.ne_of_lt (Nat.lt_succ_self a)) (option_inj n f))

theorem after (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    Only n y 3 := by
  intro ls l f
  have u := persist p.band (show 3 ≤ n by have := p.len;omega) e g l f
  rcases ranks q l f with r|r
  · omega
  exact r

theorem after_second (h : startN ≤ n) (p : Zone n z) (g : threshold n 2 < z) :
    Only n z 3 := by
  obtain ⟨s,c,_⟩ := second h
  exact after c p s.right g

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
