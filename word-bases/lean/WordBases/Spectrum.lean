module
public import WordBases.Rigidity
public import WordBases.Catalan

/-! Exact counts of feasible and rigid profiles, and a sharp finite test. -/
@[expose] public section
namespace WordBases
namespace Profiles
open SequenceProofs RisingRows Finset Runs Tiles
variable {m : ℕ}

def uniqueLists (m : ℕ) := {b : Fin m → ℕ | b ∈ actual m ∧ rigid b}

private def params (b : ↥(uniqueLists m)) : Choices m := fun i =>
  ⟨b.val i - i.val,by
    have t : b.val ∈ allowed m := actual_eq m ▸ b.property.1
    have := t.2 i
    omega⟩

private theorem entries (b : ↥(uniqueLists m)) (i : Fin m) :
    wt (realize (params b) i) = b.val i := by
  rw [realize_weight]
  have t : b.val ∈ allowed m := actual_eq m ▸ b.property.1
  exact Nat.sub_add_cancel (t.2 i).1

private theorem image :
    singletons m = Set.range (fun b : ↥(uniqueLists m) => codes (realize (params b))) := by
  ext S
  constructor
  · rintro ⟨X,s,u,r,rfl⟩
    let b : ↥(uniqueLists m) := ⟨wt ∘ X,⟨s,⟨X,u,fun _ => rfl⟩⟩,r⟩
    exact ⟨b,r _ X (realize_unit _) u (entries b) (fun _ => rfl)⟩
  · rintro ⟨b,rfl⟩
    have e : wt ∘ realize (params b) = b.val := funext (entries b)
    exact ⟨_,e.symm ▸ b.property.1.1,realize_unit (params b),by rw [e];exact b.property.2,rfl⟩

/-- The Fibonacci count is a count of sorted profiles as well as of bases. -/
theorem unique_count (m : ℕ) : (uniqueLists m).ncard = Nat.fib (m+1) := by
  have inj : Function.Injective (fun b : ↥(uniqueLists m) => codes (realize (params b))) := by
    intro b c e
    have z : params b = params c := realize_injective e
    apply Subtype.ext
    funext i
    rw [← entries b,← entries c,z]
  have e := rigid_count m
  rwa [image,Set.ncard_range_of_injective inj,Nat.card_coe_set_eq] at e

/-- Counts sorted profiles admitting at least two different unordered bases. -/
theorem multiple_count (m : ℕ) :
    (actual m \ uniqueLists m).ncard = catalan m - Nat.fib (m+1) := by
  have small : uniqueLists m ⊆ actual m := fun _ h => h.1
  have fin : (uniqueLists m).Finite := by
    apply Set.finite_of_ncard_pos
    rw [unique_count,Nat.fib_succ_eq_succ_sum]
    omega
  rw [Set.ncard_sdiff small fin,count,unique_count]

theorem realize_length (a : Choices m) (i : Fin m) : realize a i < 2^m := by
  have lo : 0 < 2^(a i).val := by positivity
  have h : 2*(2^(a i).val-1)+1 ≤ 2^((a i).val+1) := by rw [pow_succ]; omega
  have e := Nat.mul_le_mul_left (2^i.val) h
  rw [← pow_add] at e
  have c := Nat.pow_le_pow_right (n:=2) (by decide)
    (show i.val+((a i).val+1) ≤ m by have := (a i).isLt;omega)
  change 2^i.val*(2*(2^(a i).val-1)+1) - 1 < 2^m
  have := Nat.two_pow_pos m
  omega

/-- A nonrigid profile always has two witnesses differing in just one row.
One is the aligned reference, with all lengths at most m. The changed row
has at most two zero bits, so length at most m+1. -/
theorem second {b : Fin m → ℕ} (h : b ∈ actual m) (r : ¬rigid b) :
    ∃ (a : Choices m) (Y : Fin m → ℕ) (j : Fin m),
      Sharp.IsUnitFamily (realize a) ∧ Sharp.IsUnitFamily Y ∧
      (∀ i, wt (realize a i)=b i) ∧ (∀ i, wt (Y i)=b i) ∧
      (∀ i, realize a i < 2^m) ∧ (∀ i, Y i < 2^(m+1)) ∧
      Y j < 2^(b j+2) ∧ (∀ i, i≠j → realize a i=Y i) ∧
      codes (realize a) ≠ codes Y := by
  have ok : b ∈ allowed m := actual_eq m ▸ h
  by_contra none
  apply r
  apply (isolated_iff h.1 ok.2).mp
  intro X Y u v w z aligned j size fixed
  obtain ⟨a,rfl⟩ := normal_form u aligned
  by_contra different
  apply none
  refine ⟨a,Y,j,u,v,w,z,realize_length a,?_,size,fixed,different⟩
  intro i
  by_cases eq : i=j
  · subst i
    exact lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) (by have := ok.2 j; omega))
  · rw [← fixed i eq]
    exact lt_of_lt_of_le (realize_length a i) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Uniqueness below m+1 bits per word is equivalent to unrestricted uniqueness. -/
theorem cutoff_iff {b : Fin m → ℕ} (h : b ∈ actual m) :
    rigid b ↔ ∀ X Y : Fin m → ℕ,
      Sharp.IsUnitFamily X → Sharp.IsUnitFamily Y →
      (∀ i, wt (X i)=b i) → (∀ i, wt (Y i)=b i) →
      (∀ i, X i<2^(m+1)) → (∀ i, Y i<2^(m+1)) → codes X=codes Y := by
  refine ⟨fun r X Y u v w z _ _ => r X Y u v w z,?_⟩
  intro check
  by_contra r
  obtain ⟨a,Y,_,u,v,w,z,f,g,_,_,ne⟩ := second h r
  exact ne (check _ Y u v w z (fun i => lt_of_lt_of_le (f i)
    (Nat.pow_le_pow_right (by decide) (by omega))) g)

private theorem full (n : ℕ) {x : ℕ} (h : x<2^n) :
    wt x ≤ n ∧ (wt x=n → x=2^n-1) := by
  induction n generalizing x with
  | zero =>
    have e : x=0 := by simpa using h
    subst x
    simp
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨a,b⟩ := ih (x:=x/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one x with t|t
    · have e : wt x = wt (x/2) := by convert wt_even (x/2) using 2;omega
      omega
    · have e : wt x = wt (x/2)+1 := by convert wt_odd (x/2) using 2;omega
      omega

private theorem one_zero (n : ℕ) {x : ℕ} (h : x < 2^(n+1)) (w : wt x = n) :
    x+1+2^(trail x) = 2^(n+1) := by
  induction n generalizing x with
  | zero =>
    have : x=0 := by
      by_contra ne
      have := Tags.wt_pos (Nat.pos_of_ne_zero ne)
      omega
    rw [this]
    decide +kernel
  | succ n ih =>
    rw [pow_succ _ (n+1)] at h ⊢
    have half : x/2 < 2^(n+1) := by omega
    rcases Nat.mod_two_eq_zero_or_one x with t|t
    · have e : wt x = wt (x/2) := by convert wt_even (x/2) using 2;omega
      have z := (full _ half).2 (e.symm.trans w)
      have : trail x = 0 := by convert trail_even (x/2) using 2;omega
      rw [this,pow_zero]
      omega
    · have e : wt x = wt (x/2)+1 := by convert wt_odd (x/2) using 2;omega
      have z := ih half (by omega)
      have : trail x = trail (x/2)+1 := by convert trail_odd (x/2) using 2;omega
      rw [this,pow_succ]
      omega

private theorem high_sets {X : Fin (m+1) → ℕ} (h : Sharp.IsUnitFamily X)
    (w : ∀ i, wt (X i)=m) (small : ∀ i, X i<2^(m+1)) :
    codes X = (univ : Finset (Fin (m+1))).image (fun j => 2^(m+1)-2^j.val-1) := by
  have inj : Function.Injective X := by
    intro i j e
    by_contra ne
    have det0 : (blockMatrix X).det = 0 := by
      apply Matrix.det_zero_of_row_eq ne
      funext a
      simp [blockMatrix,e]
    have d := ((unit_iff_blocks _).mp h).2
    rw [det0] at d
    norm_num at d
  let t (i : Fin (m+1)) : Fin (m+1) := ⟨trail (X i),lt_of_le_of_lt (trail_le _) (h.1 i)⟩
  have eq (i) : X i + 1 + 2^(t i).val = 2^(m+1) := one_zero m (small i) (w i)
  have ti : Function.Injective t := by
    intro i j e
    apply inj
    have a := eq i
    rw [e] at a
    have b := eq j
    omega
  let f (j : Fin (m+1)) := 2^(m+1)-2^j.val-1
  have same : X = f ∘ t := by
    funext i
    change X i = 2^(m+1)-2^(t i).val-1
    have := eq i
    omega
  rw [codes,same,← image_image,image_univ_of_surjective (Finite.injective_iff_bijective.mp ti).2]

/-- The bound m+1 cannot be reduced to m, for any m at least three. -/
theorem sharp (n : ℕ) :
    let b := fun _ : Fin (n+3) => n+2
    b ∈ actual (n+3) ∧ ¬rigid b ∧
    ∀ X Y : Fin (n+3) → ℕ, Sharp.IsUnitFamily X → Sharp.IsUnitFamily Y →
      (∀ i, wt (X i)=n+2) → (∀ i, wt (Y i)=n+2) →
      (∀ i, X i<2^(n+3)) → (∀ i, Y i<2^(n+3)) → codes X=codes Y := by
  let b := fun _ : Fin (n+3) => n+2
  have ok (i : Fin (n+3)) : i.val ≤ b i ∧ b i < n+3 := by unfold b;omega
  refine ⟨?_,?_,?_⟩
  · rw [actual_eq]
    exact ⟨fun {_ _} _ => le_rfl,ok⟩
  · intro q
    have e : n+2=n := last_cut (n:=n) ok (isolated_of_rigid q) rfl
    omega
  · intro X Y u v w z f g
    exact (high_sets u w f).trans (high_sets v z g).symm

end Profiles
end WordBases
