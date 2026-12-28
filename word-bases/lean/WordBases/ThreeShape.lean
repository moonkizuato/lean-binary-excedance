module
public import WordBases.ThreeShort

/-! Only a block with one or two initial twos can be an uncut
three-solution profile. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {m n : ℕ} {c : Fin (n+3) → ℕ}

private theorem one_low (a : c ∈ Profiles.allowed (n+3)) (whole : Whole c)
    (three : (single m c).ncard=3) (low : c 0<n+2)
    (high : c (Fin.succ 0)=n+2) : c=monoProfile n ∧ 3≤n := by
  have hi (t : Fin (n+2)) : c t.succ=n+2 := by
    have g := a.1 (show Fin.succ 0≤t.succ from Fin.succ_le_succ_iff.mpr (Fin.zero_le t))
    have w := a.2 t.succ
    omega
  have p : 0<c 0 := whole 0 (by simp)
  have small : c 0≤2 := by
    by_contra no
    let x : Fin (n+2) := 0
    let y : Fin (n+2) := ⟨1,by omega⟩
    let z : Fin (n+2) := ⟨2,by omega⟩
    have good (i : Fin (n+2)) (h : i.val≤2) : Cross c 0 i.succ := by
      exact ⟨Fin.succ_pos _,by rw [Fin.val_succ];omega,by rw [hi];omega⟩
    have d := only_two_cross a.2 three (good x (by simp [x])) (good y (by unfold y; simp))
      (by simp only [x,y,Fin.ext_iff,Fin.val_zero,Fin.val_succ];omega) (good z (by unfold z;simp))
    simp only [x,y,z,Fin.ext_iff,Fin.val_zero,Fin.val_succ] at d
    omega
  have first : c 0=2 := by
    by_contra ne
    have e : c=twinProfile (n+1) := by
      funext i
      cases i using Fin.cases with
      | zero => rw [twinProfile,Fin.cons_zero];omega
      | succ i => exact hi i
    rw [e] at three
    by_cases z : n=0
    · subst n;rw [twin_three] at three;contradiction
    rw [twin_count _ (by omega)] at three
    contradiction
  have e : c=monoProfile n := by
    funext i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact hi i
  refine ⟨e,?_⟩
  rw [e] at three
  rcases (show n=1 ∨ n=2 ∨ 3≤n by omega) with rfl|rfl|h
  · have := mono_short_4 m;omega
  · have := mono_short_5 m;omega
  exact h

private theorem two_low (a : c ∈ Profiles.allowed (n+3)) (whole : Whole c)
    (three : (single m c).ncard=3) (low : c 0<n+2)
    (next : c (Fin.succ 0)<n+2) : c=doubleProfile n ∧ 3≤n := by
  let y : Fin (n+3) := Fin.succ 0
  have ey : y.val=1 := rfl
  have p : 0<c 0 := whole 0 (by simp)
  have q : 1<c y := whole y (by omega)
  have u := endpoint_cross whole a.2 0 (show c 0+1<n+3 by omega)
  have v := endpoint_cross whole a.2 y (show c y+1<n+3 by unfold y;omega)
  have same : c 0=c y := by
    apply le_antisymm (a.1 (Fin.zero_le _))
    by_contra h
    exact no_cross_chain a.2 three ⟨Fin.succ_pos _,by omega,lt_of_not_ge h⟩ v
  have ne : (0 : Fin (n+3))≠y := by simp [y]
  have hi (t : Fin (n+1)) : c t.succ.succ=n+2 := by
    have b := a.2 t.succ.succ
    by_contra bad
    have w := endpoint_cross whole a.2 t.succ.succ (by omega)
    have d := only_two_cross a.2 three u v (fun e => ne e.1) w
    rcases d with t|t
    · exact Fin.succ_ne_zero _ t.1
    exact Fin.succ_ne_zero _ (Fin.succ_injective _ t.1)
  have first : c 0=2 := by
    by_contra h
    let z : Fin (n+3) := (0 : Fin (n+1)).succ.succ
    have ez : z.val=2 := rfl
    have good : Cross c 0 z := ⟨by unfold z;exact Fin.succ_pos _,by omega,
      by unfold z;rw [hi];omega⟩
    rcases only_two_cross a.2 three u v (fun e => ne e.1) good with d|d
    · have e := congrArg Fin.val d.2
      change z.val=c 0 at e
      omega
    exact ne d.1
  have e : c=doubleProfile n := by
    funext i
    cases i using Fin.cases with
    | zero => exact first
    | succ i =>
      cases i using Fin.cases with
      | zero => exact same.symm.trans first
      | succ i => exact hi i
  refine ⟨e,?_⟩
  rw [e] at three
  rcases (show n=1 ∨ n=2 ∨ 3≤n by omega) with rfl|rfl|h
  · have := double_short_4 m;omega
  · have := double_short_5 m;omega
  exact h

theorem core_three (a : c ∈ Profiles.allowed (n+3)) (whole : Whole c)
    (three : (single m c).ncard=3) :
    (c=monoProfile n ∨ c=doubleProfile n) ∧ 3≤n := by
  have low : c 0<n+2 := by
    by_contra bad
    have eq (t) : c t=n+2 := by have := a.1 (Fin.zero_le t);have := a.2 t;omega
    have f : Flat c := by intro i j _ _;rw [eq,eq]
    have := (single_unique_iff m a.2).mpr f
    omega
  rcases lt_or_eq_of_le (show c (Fin.succ 0)≤n+2 by have := a.2 (Fin.succ 0);omega)
    with next|high
  · obtain ⟨e,g⟩ := two_low a whole three low next
    exact ⟨Or.inr e,g⟩
  obtain ⟨e,g⟩ := one_low a whole three low high
  exact ⟨Or.inl e,g⟩

end WordBases.Pieces.WindowPoly
