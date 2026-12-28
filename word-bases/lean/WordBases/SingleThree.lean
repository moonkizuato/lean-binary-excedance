module
public import WordBases.ThreeShape

/-! Exactly one of the two exceptional blocks, with all other blocks
constant. This is the three-set classification at every offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {m n r s : ℕ} {c : Fin n → ℕ}

inductive OneTriple : {n : ℕ} → (Fin n → ℕ) → Prop
  | mono (p : ℕ) : OneTriple (monoProfile (p+3))
  | double (p : ℕ) : OneTriple (doubleProfile (p+3))
  | left {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
      (ok : a ∈ Profiles.allowed r) (f : Flat a) (t : OneTriple b) :
      OneTriple (joinLists a b)
  | right {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
      (t : OneTriple a) (ok : b ∈ Profiles.allowed s) (f : Flat b) :
      OneTriple (joinLists a b)

theorem OneTriple.top (t : OneTriple c) : ∀ i, c i<n := by
  induction t with
  | mono p => exact fun i => (mono_bounds _ i).2
  | double p => exact fun i => (double_bounds _ i).2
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

theorem OneTriple.count (t : OneTriple c) (m : ℕ) : (single m c).ncard=3 := by
  induction t generalizing m with
  | mono p => exact mono_three m p
  | double p => exact double_three m p
  | left ok f _ ih =>
    rw [single_product m (fun i => (ok.2 i).2), (single_unique_iff m ok.2).mpr f,ih,one_mul]
  | right t ok f ih =>
    rw [single_product m t.top, (single_unique_iff _ ok.2).mpr f,ih,mul_one]

theorem whole_three (ok : c ∈ Profiles.allowed n)
    (g : Whole c) (three : (single m c).ncard=3) : OneTriple c := by
  have nf : ¬Flat c := fun f => by
    have := (single_unique_iff m ok.2).mpr f
    omega
  obtain ⟨i,j,cross⟩ := cross_of_not_flat ok.1 nf
  have l := cross.1
  have p := cross.2.1
  have u := cross.2.2
  have t := (ok.2 j).2
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => omega
  | 2 => omega
  | r+3 =>
    obtain ⟨e,h⟩ := core_three ok g three
    obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 s] at w
    subst r
    rcases e with rfl|rfl
    · exact OneTriple.mono _
    exact OneTriple.double _

theorem factors_three {a b : ℕ} (eq : a*b=3) :
    (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) := by
  have p : a ∣ 3 := ⟨b,eq.symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp p with rfl|rfl <;> omega

private theorem cut_three (n r s : ℕ) (eq : r+s=n) (small : r<n ∧ s<n)
    (m : ℕ) (c : Fin n → ℕ) (ok : c ∈ Profiles.allowed n)
    (cut : ∀ i, i.val<r → c i<r) (three : (single m c).ncard=3)
    (ih : ∀ l<n, ∀ d ∈ Profiles.allowed l, ∀ q : ℕ, (single q d).ncard=3 → OneTriple d) :
    OneTriple c := by
  subst n
  obtain ⟨a,oa,b,ob,rfl⟩ := split_lists ok cut
  rw [single_product m (fun i => (oa.2 i).2)] at three
  rcases factors_three three with ⟨x,y⟩|⟨x,y⟩
  · exact OneTriple.left oa ((single_unique_iff _ oa.2).mp x) (ih _ small.2 b ob _ y)
  exact OneTriple.right (ih _ small.1 a oa _ x) ob ((single_unique_iff _ ob.2).mp y)

theorem oneTriple_of_three (ok : c ∈ Profiles.allowed n) (m : ℕ)
    (three : (single m c).ncard=3) : OneTriple c := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases g : Whole c
    · exact whole_three ok g three
    unfold Whole at g
    push Not at g
    obtain ⟨i,hi,lo⟩ := g
    refine cut_three n (i.val+1) (n-(i.val+1)) (by omega) (by omega) m c ok ?_ three ?_
    · intro j le
      have := ok.1 (show j ≤ i by omega)
      omega
    · intro l h d hd q t
      exact ih l h hd q t

theorem single_three_iff (m : ℕ) (ok : c ∈ Profiles.allowed n) :
    (single m c).ncard=3 ↔ OneTriple c :=
  ⟨oneTriple_of_three ok m,fun h => h.count m⟩

theorem single_three_all (m q : ℕ) (ok : c ∈ Profiles.allowed n) :
    (single m c).ncard=3 ↔ (single q c).ncard=3 := by
  rw [single_three_iff m ok,single_three_iff q ok]

end WordBases.Pieces.WindowPoly
