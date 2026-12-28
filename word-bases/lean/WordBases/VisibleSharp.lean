module
public import WordBases.VisibleError

/-! When does the constructive count exhaust all bounded short profiles?
An extra solution at any earlier height propagates to every larger size. -/
@[expose] public section
namespace WordBases.Pieces
variable {m j L : ℕ}

def Tight (m L : ℕ) : Prop := (visible m L).ncard = witnesses m

theorem witnesses_pos (m : ℕ) : 0 < witnesses m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n+5 =>
      rw [witnesses]
      have := ih (n+4) (by omega)
      omega

theorem choices_iff (hj : 2≤j) (room : j+8≤L) :
    choices j L = 15 ↔ (bounded j (same j) L).ncard = 7 ∧
                          (bounded j (lower j) L).ncard = 8 := by
  have a := (seven_local j).trans (local_mono (M:=L) room)
  have b := (eight_local (m:=j) (by omega)).trans (local_mono (M:=L) (by omega))
  unfold choices
  omega

theorem tight_step (n L : ℕ) (room : n+10≤L) :
    Tight (n+5) L ↔ Tight (n+4) L ∧ Tight (n+3) L ∧ Tight (n+2) L ∧ choices (n+2) L=15 := by
  unfold Tight
  rw [exact_step n L (by omega),witnesses]
  constructor
  · intro eq
    have a := witness_lower (n+4) (by omega) L (by omega)
    have b := witness_lower (n+3) (by omega) L (by omega)
    have c := witness_lower (n+2) (by omega) L (by omega)
    have p := witnesses_pos (n+2)
    have d := choices_lower (n+2) L (by omega) room
    have k : choices (n+2) L=15 := by
      by_contra bad
      have := Nat.mul_le_mul (show witnesses (n+2) ≤ (visible (n+2) L).ncard from c)
        (show 16 ≤ choices (n+2) L by omega)
      omega
    rw [k] at eq
    omega
  · rintro ⟨a,b,c,e⟩
    rw [a,b,c,e,Nat.mul_comm 15]

/-- Precisely two sources of an excess, each at the given common length cap. -/
theorem tight_iff (size : 2≤m) (room : m+5≤L) :
    Tight m L ↔ (4≤m → (visible 4 L).ncard=130) ∧
      ∀ j : ℕ, 2≤j → j+3≤m → choices j L = 15 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 2 =>
      have u : Tight 2 L := exact_two room
      exact iff_of_true u ⟨fun h => by omega,fun _ _ _ => by omega⟩
    | 3 =>
      have u : Tight 3 L := exact_three room
      exact iff_of_true u ⟨fun h => by omega,fun _ _ _ => by omega⟩
    | 4 =>
      exact ⟨fun h => ⟨fun _ => h,fun _ _ _ => by omega⟩,fun h => h.1 le_rfl⟩
    | n+5 =>
      rw [tight_step n L room, ih (n+4) (by omega) (by omega) (by omega),
          ih (n+3) (by omega) (by omega) (by omega), ih (n+2) (by omega) (by omega) (by omega)]
      constructor
      · rintro ⟨⟨four,prior⟩,_,_,last⟩
        refine ⟨fun _ => four (by omega),?_⟩
        intro j hj stop
        rcases (show j+3≤n+4 ∨ j=n+2 by omega) with old|rfl
        · exact prior j hj old
        · exact last
      · rintro ⟨four,all⟩
        have u := four (by omega)
        exact ⟨⟨fun _ => u,fun j p _ => all j p (by omega)⟩,
               ⟨fun _ => u,fun j p _ => all j p (by omega)⟩,
               ⟨fun _ => u,fun j p _ => all j p (by omega)⟩,
               all (n+2) (by omega) le_rfl⟩

/-- A quantitative version. The local hypotheses are the bounded
consequences of the explicit sieves at heights four, five and six. -/
theorem excess_counts (room : 12≤L) (a : choices 2 L=15) (b : choices 3 L=15)
    (c : choices 4 L=15) (δ : ℕ) (four : (visible 4 L).ncard=130+δ) :
    (visible 5 L).ncard=176+δ ∧ (visible 6 L).ncard=546+2*δ ∧
    (visible 7 L).ncard=2672+18*δ := by
  have f := exact_step 0 L (by omega)
  have g := exact_step 1 L (by omega)
  have h := exact_step 2 L (by omega)
  norm_num only [Nat.reduceAdd] at f g h
  rw [a,exact_two (by omega),exact_three (by omega)] at f
  rw [b,exact_three (by omega)] at g
  rw [c] at h
  omega

/-- All sufficiently large length caps are tight exactly when no
larger four-row catalogue and no extra local choices ever occur. -/
theorem all_caps (size : 4≤m) :
    (∀ L : ℕ, m+5≤L → Tight m L) ↔
      (∀ L : ℕ, 9≤L → (visible 4 L).ncard=130) ∧
      ∀ j : ℕ, 2≤j → j+3≤m → ∀ L : ℕ, j+8≤L → choices j L = 15 := by
  constructor
  · intro tight
    have get (L : ℕ) := (tight_iff (m:=m) (L:=max L (m+5)) (by omega) (by omega)).mp
      (tight _ (by omega))
    constructor
    · intro L large
      have lo := initial_four.trans (visible_mono 4 large)
      exact le_antisymm ((visible_mono 4 (le_max_left L (m+5))).trans
        ((get L).1 size).le) lo
    · intro j hj top L room
      have e := (get L).2 j hj top
      refine le_antisymm (le_trans ?_ e.le) (choices_lower j L hj room)
      exact Nat.add_le_add (local_mono (le_max_left _ _)) (local_mono (le_max_left _ _))
  · rintro ⟨four,all⟩ L room
    exact (tight_iff (by omega) room).mpr
      ⟨fun _ => four L (by omega),fun j hj top => all j hj top L (by omega)⟩

end WordBases.Pieces
