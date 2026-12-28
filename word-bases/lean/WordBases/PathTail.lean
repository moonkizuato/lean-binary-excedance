module
public import WordBases.PathPool

/-! A binomial tail law gives the nonsingular and singular counts without
summing over all magnitudes. At zero, restrict to sets of distinct words. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {a d : ℕ}

def upper (q k d : ℕ) : Set (Finset ℕ) :=
  {S | ∃ a, 0<a ∧ q+1<a+d ∧ S ∈ level q k a}

def tailSize (k d : ℕ) :=
  (d+2*k).choose (2*k+1)+k*(d+2*k-1).choose (2*k+1)

theorem upper_sub (q k d : ℕ) : upper q k d ⊆ pool q k := by
  rintro S ⟨_,p,_,h⟩
  exact positive_sub q k p h

theorem same_level {S} {a b : ℕ} (pa : 0<a) (u : S ∈ level q k a)
    (v : S ∈ level q k b) : a=b := by
  obtain ⟨W,d,_,_,rfl⟩ := u
  obtain ⟨V,e,_,_,same⟩ := v
  exact d.symm.trans ((diag_of_codes (diag_inj pa d) same.symm).symm.trans e)

theorem upper_zero (q k : ℕ) : upper q k 0=∅ := by
  ext S
  exact iff_of_false (by
    rintro ⟨a,p,b,h⟩
    have := (support q k p).mp ⟨S,h⟩
    omega) (Set.notMem_empty S)

theorem upper_step (q k : ℕ) (lt : d≤q) :
    upper q k (d+1)=level q k (q+1-d) ∪ upper q k d := by
  ext S
  constructor
  · rintro ⟨a,p,b,h⟩
    by_cases e : a=q+1-d
    · exact Or.inl (e ▸ h)
    exact Or.inr ⟨a,p,by omega,h⟩
  rintro (h|⟨a,p,b,h⟩)
  · exact ⟨_,by omega,by omega,h⟩
  exact ⟨a,p,by omega,h⟩

theorem upper_disjoint (q k : ℕ) (lt : d≤q) :
    Disjoint (level q k (q+1-d)) (upper q k d) := by
  rw [Set.disjoint_left]
  rintro S u ⟨a,p,b,v⟩
  have := same_level p v u
  omega

theorem tail_step (k d : ℕ) : tailSize k (d+1)=total (d+k) k+tailSize k d := by
  unfold tailSize total
  by_cases eq : k=0
  · simp [eq,Nat.choose_one_right,Nat.choose_zero_right,Nat.add_comm]
  rw [show d+1+2*k=d+2*k+1 by omega,show d+k+k=d+2*k by omega,
    Nat.choose_succ_succ',Nat.add_sub_cancel]
  have h := Nat.choose_succ_succ' (d+2*k-1) (2*k)
  rw [show d+2*k-1+1=d+2*k by omega] at h
  rw [h,mul_add]
  omega

theorem tails (q k : ℕ) (lim : d≤q+1) : (upper q k d).ncard=tailSize k d := by
  induction d with
  | zero =>
    have b := Nat.choose_eq_zero_of_lt (show 2*k-1<2*k+1 by omega)
    simp [upper_zero,tailSize,b]
  | succ d ih =>
    have lt : d≤q := by omega
    have p : 0<q+1-d := by omega
    rw [upper_step q k lt,Set.ncard_union_eq (upper_disjoint q k lt)
        ((pool_finite q k).subset (positive_sub _ _ p))
        ((pool_finite q k).subset (upper_sub _ _ _)),
      distribution _ _ p (by omega),ih (by omega),tail_step,total,
      show q+k+1-(q+1-d)=d+k by omega]

theorem singular_eq (q k : ℕ) :
    pool q k ∩ level q k 0=pool q k \ upper q k (q+1) := by
  ext S
  constructor
  · rintro ⟨u,v⟩
    refine ⟨u,?_⟩
    rintro ⟨a,p,_,h⟩
    have := same_level p h v
    omega
  rintro ⟨u,ne⟩
  refine ⟨u,?_⟩
  obtain ⟨W,_,w,b,rfl⟩ := u
  let a := (Tiles.diagonal 0 W).det.natAbs
  by_cases e : a=0
  · exact ⟨W,e,w,b,rfl⟩
  exact False.elim (ne ⟨a,by omega,by omega,W,rfl,w,b,rfl⟩)

theorem singular (q k : ℕ) :
    (pool q k ∩ level q k 0).ncard =
      (q+k+1).choose (k+1)*(q+k).choose k-tailSize k (q+1) := by
  rw [singular_eq,Set.ncard_sdiff (upper_sub _ _ _) ((pool_finite q k).subset (upper_sub _ _ _)),
    pool_count,tails q k le_rfl]

end WordBases.Pieces.WindowPoly.Path
