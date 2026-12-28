module
public import WordBases.Factorial
public import WordBases.Fibonacci

/-! Which sorted weight profiles admit just one unordered basis? -/
@[expose] public section
namespace WordBases
namespace Tiles
open SequenceProofs RisingRows Finset
variable {m n : ℕ}

/-- At most one unordered basis realizes b. Existence is imposed separately. -/
def rigid (b : Fin m → ℕ) :=
  ∀ X Y : Fin m → ℕ, Sharp.IsUnitFamily X → Sharp.IsUnitFamily Y →
    (∀ i, wt (X i)=b i) → (∀ i, wt (Y i)=b i) → codes X=codes Y

/-- One-row test. The reference has trailing lengths 0,...,m-1.
Only the replacement may use two zeros. -/
def isolated (b : Fin m → ℕ) :=
  ∀ X Y : Fin m → ℕ, Sharp.IsUnitFamily X → Sharp.IsUnitFamily Y →
    (∀ i, wt (X i)=b i) → (∀ i, wt (Y i)=b i) →
    (∀ i, Runs.trail (X i) = i.val) →
    ∀ j, Y j < 2^(b j+2) → (∀ i, i≠j → X i=Y i) → codes X=codes Y

theorem isolated_of_rigid {b : Fin m → ℕ} (h : rigid b) : isolated b :=
  fun X Y u v w z _ _ _ _ => h X Y u v w z

private theorem odd_part (p a : ℕ) (X : Fin m → ℕ) :
    2*a+1 ∈ codes (prependEven p X) ↔ a ∈ codes X := by
  simp only [codes,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => rw [prepend_zero] at h; omega
    | succ j => rw [prepend_succ] at h; exact ⟨j,by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,prepend_succ p X i⟩

private theorem pad {b : Fin (m+1) → ℕ} (ok : ∀ i, i.val ≤ b i ∧ b i < m+1)
    {X : Fin m → ℕ} (u : Sharp.IsUnitFamily X) (w : ∀ i, wt (X i) = b i.succ - 1) :
    Sharp.IsUnitFamily (prependEven (2^(b 0)-1) X) ∧
      ∀ i, wt (prependEven (2^(b 0)-1) X i) = b i := by
  have e (i : Fin (m+1)) : wt (prependEven (2^(b 0)-1) X i) = b i := by
    cases i using Fin.cases with
    | zero => rw [prepend_zero,wt_even,wt_mersenne]
    | succ i =>
      rw [prepend_succ,wt_odd,w,Nat.sub_add_cancel (show 1 ≤ b i.succ by
        have := (ok i.succ).1;rw [Fin.val_succ] at this;omega)]
  refine ⟨⟨fun i => by rw [e]; exact (ok i).2,?_⟩,e⟩
  rw [prepend_det _ _ (by rw [wt_mersenne];exact Nat.le_of_lt_succ (ok 0).2) u.1,
    first_ones,Nat.cast_one,one_mul,u.2]

/-- Deleting the first weight and subtracting one from the others preserves
isolation, by adjoining an even word to a shifted family. -/
theorem drop_first {b : Fin (m+1) → ℕ} (ok : ∀ i, i.val ≤ b i ∧ b i < m+1)
    (h : isolated b) : isolated (fun i : Fin m => b i.succ-1) := by
  intro X Y u v w z align j size same
  obtain ⟨p,x⟩ := pad ok u w
  obtain ⟨q,y⟩ := pad ok v z
  have ord (i : Fin (m+1)) : Runs.trail (prependEven (2^(b 0)-1) X i) = i.val := by
    cases i using Fin.cases with
    | zero => simp [prepend_zero]
    | succ i => rw [prepend_succ,Runs.trail_odd,align,Fin.val_succ]
  have lim : prependEven (2^(b 0)-1) Y j.succ < 2^(b j.succ+2) := by
    have v := (ok j.succ).1
    rw [Fin.val_succ] at v
    rw [prepend_succ,show b j.succ+2=(b j.succ-1+2)+1 by omega,pow_succ]
    dsimp only at size
    omega
  have agree (i : Fin (m+1)) (ne : i ≠ j.succ) :
      prependEven (2^(b 0)-1) X i = prependEven (2^(b 0)-1) Y i := by
    cases i using Fin.cases with
    | zero => rw [prepend_zero,prepend_zero]
    | succ i => rw [prepend_succ,prepend_succ,same i (fun e => ne (congrArg Fin.succ e))]
  have e := h _ _ p q x y ord j.succ lim agree
  ext a
  rw [← odd_part (2^(b 0)-1),← odd_part (2^(b 0)-1) a Y,e]

set_option maxHeartbeats 2500000 in
private theorem triple_examples :
    ¬isolated ![1,2,2] ∧ ¬isolated ![2,2,2] := by
  constructor
  · intro h
    have e := h ![2,5,3] ![2,6,3] (by rw [unit_iff_blocks]; decide +kernel)
      (by rw [unit_iff_blocks]; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : codes ![2,5,3] ≠ codes ![2,6,3]) e
  · intro h
    have e := h ![6,5,3] ![6,10,3] (by rw [unit_iff_blocks]; decide +kernel)
      (by rw [unit_iff_blocks]; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : codes ![6,5,3] ≠ codes ![6,10,3]) e

/-- Two equal maximal weights in a rigid profile force the preceding cut. -/
theorem last_cut {b : Fin (n+3) → ℕ} (ok : ∀ i, i.val ≤ b i ∧ b i < n+3)
    (h : isolated b) (pair : b ⟨n+1,by omega⟩ = n+2) :
    b ⟨n,by omega⟩ = n := by
  induction n with
  | zero =>
    have h₀ := ok 0
    have h₂ := ok 2
    have h₁ : b 1=2 := pair
    have : b 2=2 := Nat.le_antisymm (Nat.le_of_lt_succ h₂.2) h₂.1
    change b 0=0
    rcases (show b 0=0 ∨ b 0=1 ∨ b 0=2 by omega) with t|t|t
    · exact t
    · have e : b = ![1,2,2] := by
        funext i
        rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
        · exact t
        · exact h₁
        · exact this
      rw [e] at h
      exact (triple_examples.1 h).elim
    · have e : b = ![2,2,2] := by
        funext i
        rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
        · exact t
        · exact h₁
        · exact this
      rw [e] at h
      exact (triple_examples.2 h).elim
  | succ n ih =>
    let c (i : Fin (n+3)) := b i.succ - 1
    have good (i : Fin (n+3)) : i.val ≤ c i ∧ c i < n+3 := by
      have e := ok i.succ
      rw [Fin.val_succ] at e
      unfold c
      omega
    have last : c ⟨n+1,by omega⟩ = n+2 := by
      change b ⟨n+2,by omega⟩ - 1 = n+2
      rw [pair]; omega
    have step : b ⟨n+1,by omega⟩ - 1 = n := ih good (drop_first ok h) last
    have lo : n+1 ≤ b ⟨n+1,by omega⟩ := (ok ⟨n+1,by omega⟩).1
    omega

private theorem prefix_mem {X : Fin m → ℕ} {Y : Fin n → ℕ} (u : Sharp.IsUnitFamily X)
    (v : ∀ i, m ≤ wt (Y i)) {a : ℕ} :
    a ∈ codes X ↔ a ∈ codes (Fin.append X Y) ∧ wt a < m := by
  constructor
  · rintro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨mem_image.mpr ⟨_,mem_univ _,Fin.append_left _ _ i⟩,u.1 i⟩
  · rintro ⟨ha,h⟩
    obtain ⟨i,_,eq⟩ := mem_image.mp ha
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at eq
      exact mem_image.mpr ⟨i,mem_univ _,eq⟩
    | right i =>
      rw [Fin.append_right] at eq
      have t := v i
      rw [eq] at t
      omega

private theorem restrict {X : Fin m → ℕ} {Y : Fin n → ℕ}
    (h : ∀ i, wt (X i)<m) (v : ∀ i, m ≤ wt (Y i)) (s : Monotone (wt ∘ Fin.append X Y))
    (u : Sharp.IsUnitFamily (Fin.append X Y)) (r : isolated (wt ∘ Fin.append X Y)) :
    Sharp.IsUnitFamily X ∧ isolated (wt ∘ X) := by
  have b (i : Fin n) : wt (Y i)<m+n := by
    simpa only [Fin.append_right] using u.1 (Fin.natAdd m i)
  refine ⟨((append_unit X Y h b).mp u).1,?_⟩
  obtain ⟨U,⟨good,ord,wts⟩,_⟩ := Runs.profile_unique _ ((Runs.profile_iff _ s).mp
    ⟨_,u,fun _ => rfl⟩)
  let L := fun i : Fin m => U (Fin.castAdd n i)
  let Z := fun i : Fin n => U (Fin.natAdd m i)
  have left (i : Fin m) : wt (L i) < m := by
    unfold L
    rw [wts,Function.comp_apply,Fin.append_left]
    exact h i
  have right (i : Fin n) : wt (Z i) = wt (Y i) := by
    unfold Z
    rw [wts,Function.comp_apply,Fin.append_right]
  have bz (i : Fin n) : wt (Z i)<m+n := by rw [right];exact b i
  have vz (i : Fin n) : m ≤ wt (Z i) := by rw [right];exact v i
  have adj : Sharp.IsUnitFamily (Fin.append L Z) := by
    unfold L Z
    rw [Fin.append_castAdd_natAdd]
    exact good
  have t := ((append_unit L Z left bz).mp adj).2
  have pad_right (W : Fin m → ℕ) (w : ∀ i, wt (W i)=(wt ∘ X) i) :
      ∀ i, wt (Fin.append W Z i) = (wt ∘ Fin.append X Y) i := by
    intro i
    cases i using Fin.addCases with
    | left i => rw [Function.comp_apply,Fin.append_left,Fin.append_left]; exact w i
    | right i => rw [Function.comp_apply,Fin.append_right,Fin.append_right,right]
  intro W V a c f g align j size same
  have order (i : Fin (m+n)) : Runs.trail (Fin.append W Z i) = i.val := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,align,Fin.val_castAdd]
    | right i => rw [Fin.append_right];exact ord _
  have lim : Fin.append V Z (Fin.castAdd n j) < 2^((wt ∘ Fin.append X Y) (Fin.castAdd n j)+2) := by
    rw [Fin.append_left,Function.comp_apply,Fin.append_left]
    exact size
  have agree (i : Fin (m+n)) (ne : i ≠ Fin.castAdd n j) :
      Fin.append W Z i = Fin.append V Z i := by
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Fin.append_left,same i (fun e => ne (congrArg (Fin.castAdd n) e))]
    | right i => rw [Fin.append_right,Fin.append_right]
  have eq := r _ _ ((append_unit W Z a.1 bz).mpr ⟨a,t⟩)
    ((append_unit V Z c.1 bz).mpr ⟨c,t⟩) (pad_right W f) (pad_right V g) order _ lim agree
  ext i
  rw [prefix_mem a vz,prefix_mem c vz,eq]

private theorem first_part {X : Fin m → ℕ} {Y : Fin n → ℕ}
    (s : Monotone (wt ∘ Fin.append X Y)) : Monotone (wt ∘ X) := by
  intro i j h
  have t := s (show Fin.castAdd n i ≤ Fin.castAdd n j from h)
  simpa only [Function.comp_apply,Fin.append_left] using t

private theorem tiled_last (X : Fin (m+1) → ℕ)
    (s : Monotone (wt ∘ X)) (u : Sharp.IsUnitFamily X)
    (r : isolated (wt ∘ X))
    (smaller : ∀ k, k < m+1 → ∀ V : Fin k → ℕ, Monotone (wt ∘ V) →
      Sharp.IsUnitFamily V → isolated (wt ∘ V) → Tiled V) : Tiled X := by
  let b := wt ∘ X
  have feasible := (Runs.profile_iff _ s).mp ⟨X,u,fun _ => rfl⟩
  have last : b ⟨m,by omega⟩ = m := by
    have t : m ≤ b ⟨m,by omega⟩ ∧ b ⟨m,by omega⟩ < m+1 := feasible ⟨m,by omega⟩
    omega
  by_cases step : ∀ i : Fin m, b (Fin.castAdd 1 i) < m
  · let A := fun i : Fin m => X (Fin.castAdd 1 i)
    let x := X (Fin.natAdd m (0:Fin 1))
    have ax : wt x=m := last
    have e : Fin.append A ![x] = X := by
      have t : ![x] = fun i : Fin 1 => X (Fin.natAdd m i) := by
        ext i; rw [Subsingleton.elim i 0];rfl
      rw [t];exact Fin.append_castAdd_natAdd
    rw [← e] at s u r ⊢
    have v (i : Fin 1) : m ≤ wt (![x] i) := by rw [Subsingleton.elim i 0];exact ax.ge
    obtain ⟨a,c⟩ := restrict (X:=A) step v s u r
    exact .single (smaller m (by omega) A (first_part s) a c) ax
  · push Not at step
    obtain ⟨j,hj⟩ := step
    cases m with
    | zero => exact Fin.elim0 j
    | succ n =>
      have p : b ⟨n,by omega⟩=n+1 := by
        have lower : b (Fin.castAdd 1 j) ≤ b ⟨n,by omega⟩ :=
          s (show Fin.castAdd 1 j ≤ (⟨n,by omega⟩:Fin (n+2)) from Nat.le_of_lt_succ j.isLt)
        have upper : b ⟨n,by omega⟩ < n+2 := (feasible ⟨n,by omega⟩).2
        omega
      let A := fun i : Fin n => X (Fin.castAdd 2 i)
      let x := X (Fin.natAdd n (0:Fin 2))
      let y := X (Fin.natAdd n (1:Fin 2))
      have ax : wt x=n+1 := by
        change b (Fin.natAdd n (0:Fin 2))=_
        exact p
      have ay : wt y=n+1 := last
      have small (i : Fin n) : wt (A i) < n := by
        cases n with
        | zero => exact Fin.elim0 i
        | succ k =>
          have cut : b ⟨k,by omega⟩=k := last_cut (n:=k) feasible r p
          have e : wt (A i) ≤ b ⟨k,by omega⟩ :=
            s (show Fin.castAdd 2 i ≤ (⟨k,by omega⟩:Fin (k+3)) from Nat.le_of_lt_succ i.isLt)
          omega
      have e : Fin.append A ![x,y] = X := by
        have t : ![x,y] = fun i : Fin 2 => X (Fin.natAdd n i) := by
          ext i
          rcases (by decide : ∀ j : Fin 2,j=0 ∨ j=1) i with rfl|rfl <;> rfl
        rw [t];exact Fin.append_castAdd_natAdd
      rw [← e] at s u r ⊢
      have v (i : Fin 2) : n ≤ wt (![x,y] i) := by
        rcases (by decide : ∀ j : Fin 2,j=0 ∨ j=1) i with rfl|rfl
        · exact le_trans (Nat.le_succ n) ax.ge
        · exact le_trans (Nat.le_succ n) ay.ge
      obtain ⟨a,c⟩ := restrict small v s u r
      exact .pair (smaller n (by omega) A (first_part s) a c) ax ay

private theorem sorted_append {X : Fin m → ℕ} {Y : Fin n → ℕ} {k : ℕ}
    (t : Tiled X) (hx : Monotone (wt ∘ X))
    (h : ∀ i, wt (Y i) = k) (hk : m ≤ k) : Monotone (wt ∘ Fin.append X Y) := by
  intro i j le
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Function.comp_apply,Fin.append_right,Fin.append_left,h] <;>
    simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at le
  · exact hx le
  · exact le_trans (tiled_bound t _).le hk
  · omega
  · exact le_rfl

theorem sorted {X : Fin m → ℕ} (t : Tiled X) : Monotone (wt ∘ X) := by
  induction t with
  | empty => exact fun {i} => Fin.elim0 i
  | @single n X x old a ih =>
    apply sorted_append (Y:=![x]) old ih _ le_rfl
    intro i
    rw [Subsingleton.elim i 0]
    exact a
  | @pair n X x y old a b ih =>
    apply sorted_append (Y:=![x,y]) old ih _ (Nat.le_succ n)
    intro i
    rcases (by decide : ∀ j : Fin 2,j=0 ∨ j=1) i with rfl|rfl
    · exact a
    · exact b

private theorem necessary (m : ℕ) (X : Fin m → ℕ) (s : Monotone (wt ∘ X))
    (u : Sharp.IsUnitFamily X) (r : isolated (wt ∘ X)) : Tiled X := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact .empty X
    | succ m => exact tiled_last X s u r ih

/-- The rigid profiles are exactly the tiled ones, with no word-length cutoff. -/
theorem rigid_iff {X : Fin m → ℕ} (s : Monotone (wt ∘ X)) (u : Sharp.IsUnitFamily X) :
    rigid (wt ∘ X) ↔ Tiled X := by
  refine ⟨fun r => necessary m X s u (isolated_of_rigid r),?_⟩
  intro t Y Z v w y z
  exact (unique t u v (fun i => (y i).symm)).symm.trans (unique t u w (fun i => (z i).symm))

/-- Testing single replacements of the aligned witness suffices for global uniqueness. -/
theorem isolated_iff {b : Fin m → ℕ} (hb : Monotone b)
    (valid : ∀ i, i.val ≤ b i ∧ b i < m) : isolated b ↔ rigid b := by
  refine ⟨?_,isolated_of_rigid⟩
  intro h
  obtain ⟨X,⟨u,_,w⟩,_⟩ := Runs.profile_unique b valid
  have e : wt ∘ X = b := funext w
  rw [← e] at h hb ⊢
  exact (rigid_iff hb u).mpr (necessary _ _ hb u h)

/-- Count the unique bases by an intrinsic condition on the weight profile. -/
def singletons (m : ℕ) : Set (Finset ℕ) :=
  {S | ∃ X : Fin m → ℕ, Monotone (wt ∘ X) ∧ Sharp.IsUnitFamily X ∧
    rigid (wt ∘ X) ∧ S = codes X}

theorem singletons_eq (m : ℕ) : singletons m = ↑(lists m) := by
  ext S
  constructor
  · rintro ⟨X,s,u,r,e⟩
    exact mem_lists.mpr ⟨X,(rigid_iff s u).mp r,u,e⟩
  · intro h
    obtain ⟨X,t,u,e⟩ := mem_lists.mp h
    exact ⟨X,sorted t,u,(rigid_iff (sorted t) u).mpr t,e⟩

theorem rigid_count (m : ℕ) : (singletons m).ncard = Nat.fib (m+1) := by
  rw [singletons_eq,Set.ncard_coe_finset,lists_card]

end Tiles
end WordBases
