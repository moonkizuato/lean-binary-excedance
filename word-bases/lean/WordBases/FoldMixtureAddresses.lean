module
public import WordBases.FoldMixtureUnique

/-! Every half-integer address occurs on the common minimizing path. Thus agreement on the forced ends is sufficient for period bounds, and the path itself determines all remaining bits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem locate (k : ℕ) :
    ∃ m : ℕ, 67500 ≤ m ∧ fullCount m ≤ k ∧ k < fullCount (m+1) := by
  obtain ⟨a,b,c,d⟩ := label_facts (k+1)
  have t := full_formula a
  rw [b] at t
  refine ⟨_,a,?_,?_⟩
  · omega
  rw [full_next a]
  omega

theorem inside_address (h : 67500 ≤ m) (a : fullCount m < k) (b : k < fullCount (m+1)) :
    ∃ n : ℕ, 675000001 ≤ n ∧ count3 n=k+1 ∧ follow n=targetShift n-1/2 := by
  rw [full_next h] at b
  let j := k+1-fullCount m
  have l : 2 ≤ j := by unfold j;omega
  have r : j ≤ runLength m := by unfold j;omega
  have e : beginCell m+j ≤ endBlock m := by unfold runLength at r;omega
  have t := begin_bound h
  have d : count3 (beginCell m+j)=k+1 := by
    rw [count_at_offset h (by omega) r]
    unfold j
    omega
  refine ⟨beginCell m+j,by omega,d,?_⟩
  rw [(rise_run t (Nat.le_add_right _ j) (fun _ u v => up h u (v.trans_le e))).1,start_turn h]
  apply max_eq_left
  have u : (fullCount m:ℝ)+1 ≤ k := by exact_mod_cast a
  rw [targetShift,targetShift,begin_value h,d,Nat.cast_succ]
  linarith only [u,(trend_changes h).1,trend_mono (by omega) e]

theorem only_directions (rule : ℕ → Bool)
    (q : ∀ n : ℕ, 675000001 ≤ n → chosen rule follow n=count3 n) :
    rule=directions := by
  funext k
  obtain ⟨m,h,a,b⟩ := locate k
  rcases eq_or_lt_of_le a with e|e
  · have t := (upper_iff rule (start_turn h)).mp (q _ (begin_bound h))
    rw [begin_value h,e] at t
    exact t.trans ((directions_iff _).mpr ⟨m,h,e⟩).symm
  obtain ⟨n,p,g,r⟩ := inside_address h e b
  exact ((lower_iff rule r g).mp (q n p)).trans (between_false h e b).symm

theorem unique_rule (rule : ℕ → Bool)
    (q : ∀ n : ℕ, 675000001 ≤ n → chosen rule dft n=count3 n)
    (v : ∀ M : ℕ, 675000001 ≤ M → variation dft M=variation follow M) :
    rule=directions ∧ ∀ n : ℕ, 675000001 ≤ n → dft n=follow n := by
  have a : ∀ M : ℕ, Tracks dft M := fun M =>
    fits_tracks (chosen_near rule _) (fun n h _ => q n h)
  have t := fun n (h : 675000001 ≤ n) => only_follow a v h
  refine ⟨only_directions rule ?_,t⟩
  intro n h
  have e := q n h
  unfold chosen halfDown rounded at e ⊢
  rwa [t n h] at e

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
