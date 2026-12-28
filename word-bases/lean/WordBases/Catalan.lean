module
public import WordBases.Factorial
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! A direct Catalan recursion for the realizable nondecreasing weight lists.
Split at the first index k such that b k = k. -/
@[expose] public section
namespace WordBases
namespace Profiles
open SequenceProofs Finset

/-- These are the sorted profiles realized by actual bases. -/
def actual (m : ℕ) : Set (Fin m → ℕ) :=
  {b | Monotone b ∧ ∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧ ∀ i, wt (W i) = b i}

def allowed (m : ℕ) : Set (Fin m → ℕ) :=
  {b | Monotone b ∧ ∀ i, i.val ≤ b i ∧ b i < m}

theorem actual_eq (m : ℕ) : actual m = allowed m := by
  ext b
  exact and_congr_right fun hb => Runs.profile_iff b hb

abbrev Profile (m : ℕ) := ↥(allowed m)

private noncomputable abbrev finiteProfiles (m : ℕ) : Fintype (Profile m) :=
  Fintype.ofInjective (fun x : Profile m => fun i : Fin m => (⟨x.val i,(x.property.2 i).2⟩:Fin m))
    (by
      intro x y h
      exact Subtype.ext (funext fun i => congrArg (@Fin.val m) (congrFun h i)))

variable {n : ℕ}

private def prior (k : Fin (n+1)) (i : Fin k.val) : Fin (n+1) := ⟨i.val,by omega⟩
private def later (k : Fin (n+1)) (i : Fin (n-k.val)) : Fin (n+1) :=
  ⟨k.val+1+i.val,by omega⟩

private def combine (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val))
    (i : Fin (n+1)) : ℕ :=
  if h : i.val < k.val then x.val ⟨i.val,h⟩ + 1
  else if h' : k.val < i.val then k.val+1+y.val ⟨i.val-(k.val+1),by omega⟩
  else k.val

private theorem before (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val))
    (i : Fin (n+1)) (hi : i.val < k.val) :
    combine k x y i = x.val ⟨i.val,hi⟩ + 1 := by
  rw [combine,dite_eq_left hi]

private theorem after (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val))
    (i : Fin (n+1)) (hi : k.val < i.val) :
    combine k x y i = k.val+1+y.val ⟨i.val-(k.val+1),by omega⟩ := by
  rw [combine,dite_eq_right (by omega : ¬i.val < k.val),dite_eq_left hi]

private theorem pivot (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val)) :
    combine k x y k = k.val := by simp [combine]

private theorem bounds (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val))
    (i : Fin (n+1)) : i.val ≤ combine k x y i ∧ combine k x y i < n+1 := by
  rcases lt_trichotomy i.val k.val with a|a|a
  · rw [before _ _ _ i a]
    have p := x.property.2 ⟨i.val,a⟩
    simp only at p
    omega
  · rw [Fin.ext a,pivot];exact ⟨le_rfl,k.isLt⟩
  · rw [after _ _ _ i a]
    have p := y.property.2 ⟨i.val-(k.val+1),by omega⟩
    simp only at p
    omega

private theorem increasing (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val)) :
    Monotone (combine k x y) := by
  intro i j h
  have hj : i.val ≤ j.val := h
  by_cases a : j.val < k.val
  · have b : i.val < k.val := by omega
    rw [before _ _ _ i b,before _ _ _ j a]
    exact Nat.add_le_add_right (x.property.1 (show (⟨i.val,b⟩:Fin k.val) ≤ ⟨j.val,a⟩ from hj)) _
  by_cases b : k.val < i.val
  · rw [after _ _ _ i b,after _ _ _ j (by omega)]
    exact Nat.add_le_add_left (y.property.1 (by rw [Fin.le_def];simp only;omega)) _
  have low := (bounds k x y j).1
  rcases lt_or_eq_of_le (le_of_not_gt b) with hi|hi
  · rw [before _ _ _ i hi]
    have p := (x.property.2 ⟨i.val,hi⟩).2
    omega
  · rw [Fin.ext hi,pivot]
    omega

abbrev Pieces (n : ℕ) := (k : Fin (n+1)) × Profile k.val × Profile (n-k.val)

private def assemble (p : Pieces n) : Profile (n+1) :=
  ⟨combine p.1 p.2.1 p.2.2,increasing _ _ _,bounds _ _ _⟩

private theorem early (k : Fin (n+1)) (x : Profile k.val) (y : Profile (n-k.val))
    {i : Fin (n+1)} (hi : i.val < k.val) : i.val < combine k x y i := by
  rw [before _ _ _ i hi]
  exact Nat.lt_succ_of_le (x.property.2 ⟨i.val,hi⟩).1

private theorem assembly_injective : Function.Injective (assemble (n:=n)) := by
  rintro ⟨k,x,y⟩ ⟨l,X,Y⟩ eq
  have f : combine k x y = combine l X Y := congrArg Subtype.val eq
  have p : k = l := by
    rcases lt_trichotomy k.val l.val with a|a|a
    · have z := early l X Y a
      rw [← f,pivot] at z;omega
    · exact Fin.ext a
    · have z := early k x y a
      rw [f,pivot] at z;omega
  subst l
  have ex : x=X := by
    apply Subtype.ext
    funext i
    have e := congrFun f (prior k i)
    rw [before _ _ _ _ i.isLt,before _ _ _ _ i.isLt] at e
    exact Nat.add_right_cancel e
  have ey : y=Y := by
    apply Subtype.ext
    funext i
    have e := congrFun f (later k i)
    have h : k.val < (later k i).val := by unfold later;simp only;omega
    rw [after _ _ _ _ h,after _ _ _ _ h] at e
    simpa only [later,Nat.add_sub_cancel_left,Fin.eta] using Nat.add_left_cancel e
  subst X;subst Y;rfl

private theorem assembly_surjective : Function.Surjective (assemble (n:=n)) := by
  intro p
  let b := p.val
  let D := univ.filter (fun i : Fin (n+1) => b i=i.val)
  have last : b (Fin.last n) = n := by
    have h : n ≤ b (Fin.last n) ∧ b (Fin.last n) < n+1 := p.property.2 (Fin.last n)
    omega
  have ne : D.Nonempty := ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,last⟩⟩
  let k := D.min' ne
  have fixK : b k=k.val := (mem_filter.mp (D.min'_mem ne)).2
  have earlier (i : Fin k.val) : i.val < b (prior k i) := by
    have h : i.val ≤ b (prior k i) := (p.property.2 (prior k i)).1
    refine lt_of_le_of_ne h ?_
    intro e
    have t : prior k i ∈ D := mem_filter.mpr ⟨mem_univ _,e.symm⟩
    have : k.val ≤ i.val := D.min'_le _ t
    omega
  let x : Profile k.val := ⟨fun i => b (prior k i)-1, by
    constructor
    · intro i j h
      exact Nat.sub_le_sub_right (p.property.1 (show prior k i ≤ prior k j from h)) _
    · intro i
      have near : b (prior k i) ≤ b k :=
        p.property.1 (show prior k i ≤ k from i.isLt.le)
      have := earlier i
      dsimp only
      omega⟩
  let y : Profile (n-k.val) := ⟨fun i => b (later k i)-(k.val+1),by
    constructor
    · intro i j h
      exact Nat.sub_le_sub_right (p.property.1 (show later k i ≤ later k j from
        Nat.add_le_add_left (show i.val ≤ j.val from h) _)) _
    · intro i
      have : k.val+1+i.val ≤ b (later k i) ∧ b (later k i)<n+1 := p.property.2 (later k i)
      dsimp only
      omega⟩
  refine ⟨⟨k,x,y⟩,Subtype.ext ?_⟩
  change combine k x y = b
  funext i
  rcases lt_trichotomy i.val k.val with a|a|a
  · rw [before _ _ _ _ a]
    have := earlier ⟨i.val,a⟩
    change i.val < b i at this
    change b i - 1 + 1 = b i
    omega
  · rw [Fin.ext a,pivot,fixK]
  · rw [after _ _ _ _ a]
    let j : Fin (n-k.val) := ⟨i.val-(k.val+1),by omega⟩
    have t : later k j = i := by
      apply Fin.ext
      change k.val+1+(i.val-(k.val+1))=i.val
      omega
    change k.val+1+(b (later k j)-(k.val+1))=b i
    rw [t]
    have lo : i.val ≤ b i := (p.property.2 i).1
    omega

private theorem step (n : ℕ) :
    (allowed (n+1)).ncard =
      ∑ k : Fin (n+1), (allowed k.val).ncard * (allowed (n-k.val)).ncard := by
  let fp (j : ℕ) : Fintype (Profile j) := finiteProfiles j
  let e := Equiv.ofBijective (assemble (n:=n)) ⟨assembly_injective,assembly_surjective⟩
  change Nat.card (Profile (n+1)) =
    ∑ k : Fin (n+1), Nat.card (Profile k.val) * Nat.card (Profile (n-k.val))
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr e]
  simp only [Pieces,Fintype.card_sigma,Fintype.card_prod]

private theorem base : (allowed 0).ncard = 1 := by
  have e : allowed 0 = {fun _ => 0} := by
    ext b
    constructor
    · intro _
      exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
    · intro _
      exact ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [e,Set.ncard_singleton]

/-- The number of distinct sorted weight profiles attained at arity m. -/
theorem count (m : ℕ) : (actual m).ncard = catalan m := by
  rw [actual_eq]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [base,catalan_zero]
    | succ n =>
      rw [step,catalan_succ]
      refine sum_congr rfl fun k _ => ?_
      rw [ih k.val k.isLt,ih (n-k.val) (by omega)]

theorem closed_count (m : ℕ) :
    (actual m).ncard = m.centralBinom / (m+1) := by
  rw [count,catalan_eq_centralBinom_div]

end Profiles
end WordBases
