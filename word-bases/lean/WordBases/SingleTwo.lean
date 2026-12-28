module
public import WordBases.TwinShape

/-! Classification of the profiles having exactly two solutions for the
one-zero problem. All offsets, arbitrary length and arbitrary cuts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {m n r s : ℕ} {c : Fin n → ℕ}

theorem OneTwin.top (t : OneTwin c) : ∀ i, c i<n := by
  induction t with
  | core big => exact fun i => (twin_bounds _ i).2
  | @left r s a b ok _ _ ih =>
    intro i
    cases i using Fin.addCases with
    | left i => rw [joinLists,Fin.append_left];have := ok.2 i;omega
    | right j => rw [joinLists,Fin.append_right,raised];have := ih j;omega
  | @right r s a b _ ok _ ih =>
    intro i
    cases i using Fin.addCases with
    | left i => rw [joinLists,Fin.append_left];have := ih i;omega
    | right j => rw [joinLists,Fin.append_right,raised];have := ok.2 j;omega

theorem OneTwin.count (t : OneTwin c) (m : ℕ) : (single m c).ncard=2 := by
  induction t generalizing m with
  | core big => exact twin_count m big
  | left ok f _ ih =>
    rw [single_product m (fun i => (ok.2 i).2), (single_unique_iff m ok.2).mpr f,ih,one_mul]
  | right t ok f ih =>
    rw [single_product m t.top, (single_unique_iff _ ok.2).mpr f,ih,mul_one]

theorem split_lists {c : Fin (r+s) → ℕ} (ok : c ∈ Profiles.allowed (r+s))
    (cut : ∀ i, i.val<r → c i<r) :
    ∃ a ∈ Profiles.allowed r, ∃ b ∈ Profiles.allowed s, c=joinLists a b := by
  let a := fun i : Fin r => c (i.castAdd s)
  let b := fun j : Fin s => c (Fin.natAdd r j)-r
  refine ⟨a,⟨?_,?_⟩,b,⟨?_,?_⟩,?_⟩
  · intro i j le
    exact ok.1 (show i.castAdd s ≤ j.castAdd s from le)
  · exact fun i => ⟨(ok.2 (i.castAdd s)).1,cut (i.castAdd s) i.isLt⟩
  · intro i j le
    exact Nat.sub_le_sub_right (ok.1 (show Fin.natAdd r i ≤ Fin.natAdd r j by
      simp only [Fin.le_def,Fin.val_natAdd] at le ⊢;omega)) _
  · intro i
    have e := ok.2 (Fin.natAdd r i)
    rw [Fin.val_natAdd] at e
    unfold b
    omega
  · funext i
    cases i using Fin.addCases with
    | left i => rw [joinLists,Fin.append_left]
    | right j =>
      rw [joinLists,Fin.append_right,raised]
      have e := ok.2 (Fin.natAdd r j)
      rw [Fin.val_natAdd] at e
      unfold b
      omega

theorem factors_two {a b : ℕ} (eq : a*b=2) :
    (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by
  have p : a ∣ 2 := ⟨b,eq.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp p with rfl|rfl <;> omega

private theorem cut_two (n r s : ℕ) (eq : r+s=n) (small : r<n ∧ s<n)
    (m : ℕ) (c : Fin n → ℕ) (ok : c ∈ Profiles.allowed n)
    (cut : ∀ i, i.val<r → c i<r) (two : (single m c).ncard=2)
    (ih : ∀ l<n, ∀ d ∈ Profiles.allowed l, ∀ q : ℕ, (single q d).ncard=2 → OneTwin d) :
    OneTwin c := by
  subst n
  obtain ⟨a,oa,b,ob,rfl⟩ := split_lists ok cut
  rw [single_product m (fun i => (oa.2 i).2)] at two
  rcases factors_two two with ⟨x,y⟩|⟨x,y⟩
  · exact OneTwin.left oa ((single_unique_iff _ oa.2).mp x) (ih _ small.2 b ob _ y)
  exact OneTwin.right (ih _ small.1 a oa _ x) ob ((single_unique_iff _ ob.2).mp y)

theorem oneTwin_of_two (ok : c ∈ Profiles.allowed n) (m : ℕ)
    (two : (single m c).ncard=2) : OneTwin c := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases g : Whole c
    · exact whole_two ok g two
    unfold Whole at g
    push Not at g
    obtain ⟨i,hi,lo⟩ := g
    refine cut_two n (i.val+1) (n-(i.val+1)) (by omega) (by omega) m c ok ?_ two ?_
    · intro j le
      have := ok.1 (show j ≤ i by omega)
      omega
    · intro l h d hd q t
      exact ih l h hd q t

theorem single_two_iff (m : ℕ) (ok : c ∈ Profiles.allowed n) :
    (single m c).ncard=2 ↔ OneTwin c :=
  ⟨oneTwin_of_two ok m,fun h => h.count m⟩

theorem single_two_all (m q : ℕ) (ok : c ∈ Profiles.allowed n) :
    (single m c).ncard=2 ↔ (single q c).ncard=2 := by
  rw [single_two_iff m ok,single_two_iff q ok]

end WordBases.Pieces.WindowPoly
