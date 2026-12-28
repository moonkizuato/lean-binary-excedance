module
public import WordBases.Seeds
public import WordBases.Forced

/-! The first gap in the multiplicity spectrum. An admissible profile is
rigid, has exactly six realizations, or has at least seven. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open Profiles
open scoped ENat
variable {m n : ℕ} {b : Fin m → ℕ}

/-- Begin with (1,2,2) and adjoin arbitrary singleton and pair blocks. -/
inductive SixShape : {m : ℕ} → (Fin m → ℕ) → Prop where
  | start : SixShape ![1,2,2]
  | more {m n : ℕ} {b : Fin m → ℕ} (old : SixShape b) (hn : n=1 ∨ n=2) :
      SixShape (extend b n)

theorem extend_allowed (ok : b ∈ allowed m) (hn : 1 ≤ n) : extend b n ∈ allowed (m+n) := by
  constructor
  · intro i j le
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [extend,Fin.append_left,Fin.append_right] <;>
      simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at le
    · exact ok.1 le
    · rename_i i _
      have := (ok.2 i).2
      omega
    · omega
    · exact le_rfl
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [extend,Fin.append_left,Fin.val_castAdd]
      have := ok.2 i
      omega
    | right j =>
      rw [extend,Fin.append_right,Fin.val_natAdd]
      omega

private theorem start_ok : ![1,2,2] ∈ allowed 3 := by
  constructor
  · intro i j
    revert i j
    decide
  · decide

theorem SixShape.spec (h : SixShape b) :
    b ∈ allowed m ∧ (fiber b).encard = 6 ∧ many b 6 := by
  induction h with
  | start => exact ⟨start_ok,six_exact,six_start⟩
  | more _ hn ih =>
    exact ⟨extend_allowed ih.1 (by omega), (extend_count ih.1 hn).trans ih.2.1,
      ih.2.2.extend_tail hn⟩

private def alt (b : Fin m → ℕ) : Prop :=
  (fiber b).encard=1 ∨ SixShape b ∨ many b 7

private theorem peel {b : Fin (m+n) → ℕ} (ok : b ∈ allowed (m+n))
    (cut : ∀ i : Fin m, b (i.castAdd n) < m)
    (last : ∀ j : Fin n, b (Fin.natAdd m j)=m+n-1)
    (hn : n=1 ∨ n=2)
    (ih : ∀ c : Fin m → ℕ, c ∈ allowed m → alt c) : alt b := by
  let c (i : Fin m) := b (i.castAdd n)
  have hc : c ∈ allowed m := ⟨fun {i j} h => ok.1 (show i.castAdd n ≤ j.castAdd n from h),
    fun i => ⟨(ok.2 (i.castAdd n)).1,cut i⟩⟩
  have e : b = extend c n := by
    funext i
    cases i using Fin.addCases with
    | left i => rw [extend,Fin.append_left]
    | right i => rw [extend,Fin.append_right];exact last i
  rw [e]
  rcases ih c hc with a|a|a
  · exact Or.inl ((extend_count hc hn).trans a)
  · exact Or.inr (Or.inl (.more a hn))
  · exact Or.inr (Or.inr (a.extend_tail hn))

private theorem smaller {b : Fin (m+1) → ℕ} (ok : b ∈ allowed (m+1)) :
    (fun i : Fin m => b i.succ - 1) ∈ allowed m := by
  refine ⟨fun {_ _} h => Nat.sub_le_sub_right (ok.1 (Fin.succ_le_succ_iff.mpr h)) _,?_⟩
  intro i
  have t := ok.2 i.succ
  rw [Fin.val_succ] at t
  dsimp only
  omega

private theorem last_eq {b : Fin (m+1) → ℕ} (ok : b ∈ allowed (m+1)) :
    b (Fin.last m)=m := by
  have h : m ≤ b (Fin.last m) ∧ b (Fin.last m)<m+1 := ok.2 (Fin.last m)
  omega

/-- A long last block at arity at least four supplies seven witnesses. -/
private theorem last_long {b : Fin (n+4) → ℕ} (ok : b ∈ allowed (n+4))
    (p : n+1 < b ⟨n+1,by omega⟩) (q : b ⟨n+2,by omega⟩=n+3) :
    many b 7 := by
  induction n with
  | zero =>
    have b₁ : 1 < b 1 := p
    have b₂ : b 2=3 := q
    have b₃ : b 3=3 := last_eq ok
    have h := (ok.2 1).2
    rcases (show b 1=2 ∨ b 1=3 by omega) with e|e
    · have a := ok.1 (by decide : (0:Fin 4) ≤ 1)
      have t : b = ![b 0,2,3,3] := by
        funext i
        rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
        · rfl
        · exact e
        · exact b₂
        · exact b₃
      rw [t]
      exact seven_four _ (by omega)
    · apply pad ok
      have t : (fun i : Fin 3 => b i.succ - 1) = ![2,2,2] := by
        funext i
        rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
        · change b 1 - 1 = 2; omega
        · change b 2 - 1 = 2; omega
        · change b 3 - 1 = 2; omega
      rw [t]
      exact seven_start
  | succ n ih =>
    apply pad ok
    change n+2 < b ⟨n+2,by omega⟩ at p
    change b ⟨n+3,by omega⟩=n+4 at q
    apply ih (smaller ok)
    · change n+1 < b ⟨n+2,by omega⟩ - 1
      omega
    · change b ⟨n+3,by omega⟩ - 1 = n+3
      omega

private theorem last_three {b : Fin (n+3) → ℕ} (ok : b ∈ allowed (n+3))
    (p : n < b ⟨n,by omega⟩) (q : b ⟨n+1,by omega⟩=n+2) : alt b := by
  cases n with
  | succ n => exact Or.inr (Or.inr (last_long ok p q))
  | zero =>
    have h : 0 < b 0 := p
    have h₁ : b 1=2 := q
    have h₂ : b 2=2 := last_eq ok
    have e : b = ![b 0,2,2] := by
      funext i
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
      · rfl
      · exact h₁
      · exact h₂
    have lt := (ok.2 0).2
    rw [e]
    rcases (show b 0=1 ∨ b 0=2 by omega) with t|t
    · rw [t]; exact Or.inr (Or.inl .start)
    · rw [t]; exact Or.inr (Or.inr seven_start)

private theorem step_pair {b : Fin (n+2) → ℕ} (ok : b ∈ allowed (n+2))
    (p : b ⟨n,by omega⟩ = n+1)
    (ih : ∀ c : Fin n → ℕ, c ∈ allowed n → alt c) : alt b := by
  by_cases cut : ∀ i : Fin n, b (i.castAdd 2) < n
  · apply peel ok cut _ (Or.inr rfl) ih
    intro j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact p
    · exact last_eq ok
  push Not at cut
  obtain ⟨i,hi⟩ := cut
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have t : b (i.castAdd 2) ≤ b ⟨n,by omega⟩ :=
      ok.1 (show i.castAdd 2 ≤ (⟨n,by omega⟩ : Fin (n+3)) from Nat.le_of_lt_succ i.isLt)
    exact last_three ok (hi.trans t) p

private theorem classify (m : ℕ) (b : Fin m → ℕ) (ok : b ∈ allowed m) : alt b := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have e : b ∈ actual 0 := (actual_eq 0).symm ▸ ok
      apply Or.inl
      apply (singleton_iff e).mpr
      intro X Y _ _ _ _
      rw [Subsingleton.elim X Y]
    | succ m =>
      by_cases cut : ∀ i : Fin m, b (i.castAdd 1) < m
      · apply peel ok cut _ (Or.inl rfl) (ih m (by omega))
        intro j
        rw [Subsingleton.elim j 0]
        exact last_eq ok
      push Not at cut
      obtain ⟨i,hi⟩ := cut
      cases m with
      | zero => exact Fin.elim0 i
      | succ n =>
        have t : b (i.castAdd 1) ≤ b ⟨n,by omega⟩ :=
          ok.1 (show i.castAdd 1 ≤ (⟨n,by omega⟩ : Fin (n+2)) from Nat.le_of_lt_succ i.isLt)
        have h : b ⟨n,by omega⟩ < n+2 := (ok.2 _).2
        exact step_pair ok (by omega) (ih n (by omega))

/-- The first gap in the full, unbounded multiplicity spectrum. -/
theorem gap (h : b ∈ actual m) :
    (fiber b).encard=1 ∨ (fiber b).encard=6 ∨ 7 ≤ (fiber b).encard := by
  rcases classify m b (actual_eq m ▸ h) with e|s|t
  · exact Or.inl e
  · exact Or.inr (Or.inl s.spec.2.1)
  · exact Or.inr (Or.inr (by simpa using t.total))

theorem six_iff (h : b ∈ actual m) : (fiber b).encard=6 ↔ SixShape b := by
  refine ⟨fun e => ?_,fun s => s.spec.2.1⟩
  rcases classify m b (actual_eq m ▸ h) with p|s|t
  · rw [e] at p
    norm_num at p
  · exact s
  · have z := t.total
    rw [e] at z
    norm_num at z

/-- For each threshold at most seven there is a sharp common word length. -/
theorem threshold (h : b ∈ actual m) (k : ℕ) (hi : k ≤ 7) :
    (k : ℕ∞) ≤ (fiber b).encard ↔
      (k : ℕ∞) ≤ (limited b (m+extra (k-1))).encard := by
  refine ⟨fun a => ?_,fun l => l.trans (Set.encard_le_encard fun _ hs => hs.1)⟩
  rcases classify m b (actual_eq m ▸ h) with p|s|t
  · apply (first h).lower
    rw [p] at a
    exact Nat.cast_le (α:=ℕ∞) |>.mp (by simpa using a)
  · apply s.spec.2.2.lower
    rw [s.spec.2.1] at a
    exact Nat.cast_le (α:=ℕ∞) |>.mp (by simpa using a)
  · exact t.lower hi

end Multiplicity
end WordBases
