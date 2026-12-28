module
public import WordBases.Products

/-! Inserting zero runs in a single row certifies infinite fibers. Two integer
right inverses suffice, and the result persists under two profile operations. -/
@[expose] public section
namespace WordBases
namespace Rays
open SequenceProofs RisingRows Finset Multiplicity
variable {m n : ℕ} {b : Fin m → ℕ} {c : Fin n → ℕ}

/-- Arbitrarily large codes are equivalent to infinitely many unordered sets. -/
theorem unbounded_iff (b : Fin m → ℕ) :
    (fiber b).Infinite ↔ ∀ N : ℕ, ∃ S ∈ fiber b, ∃ x ∈ S, N < x := by
  constructor
  · intro h N
    by_contra none
    apply h
    apply (finite_toSet (range (N+1)).powerset).subset
    intro S hs
    exact mem_powerset.mpr fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr
      (le_of_not_gt fun lt => none ⟨S,hs,x,hx,lt⟩))
  · intro h fin
    have all : (⋃ S ∈ fiber b, (↑S : Set ℕ)).Finite := fin.biUnion fun S _ => finite_toSet S
    obtain ⟨N,bound⟩ := all.bddAbove
    obtain ⟨S,hs,x,hx,lt⟩ := h N
    exact lt.not_ge (bound (Set.mem_biUnion hs (show x ∈ (↑S : Set ℕ) from hx)))

/-- The infinite part can be followed by any feasible later pieces. -/
theorem addTail (s : (fiber b).Infinite) (t : ∀ i, i.val ≤ c i ∧ c i < n) :
    (fiber (Fin.append b (fun i => c i + m))).Infinite := by
  obtain ⟨Y,⟨v,_,z⟩,_⟩ := Runs.profile_unique c t
  apply (unbounded_iff _).mpr
  intro N
  obtain ⟨_,⟨X,u,w,rfl⟩,x,hx,lt⟩ := (unbounded_iff _).mp s N
  refine ⟨codes (join X Y),⟨_,join_unit u v,?_,rfl⟩,x,join_mem.mpr (Or.inl hx),lt⟩
  intro i
  cases i using Fin.addCases with
  | left i => rw [join_left,Fin.append_left,w]
  | right i => rw [join_right,Fin.append_right,wt_append,z]

theorem append (s : (fiber b).Infinite) (t : c ∈ Profiles.actual n) :
    (fiber (Fin.append b (fun i => c i + m))).Infinite := by
  rw [Profiles.actual_eq] at t
  exact addTail s t.2

/-- An initial weight may be restored with the even-row construction. -/
theorem addRow {a : Fin (m+1) → ℕ} (ok : ∀ i, i.val ≤ a i ∧ a i < m+1)
    (h : (fiber (drop a)).Infinite) : (fiber a).Infinite := by
  apply (unbounded_iff _).mpr
  intro N
  obtain ⟨_,⟨X,u,w,rfl⟩,x,hx,lt⟩ := (unbounded_iff _).mp h N
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  let p := 2^(a 0)-1
  have first : wt p = a 0 := wt_mersenne _
  have small : a 0 ≤ m := Nat.le_of_lt_succ (ok 0).2
  let Y := prependEven p X
  have wy (j : Fin (m+1)) : wt (Y j) = a j := by
    unfold Y
    cases j using Fin.cases with
    | zero => rw [prepend_zero,wt_even,first]
    | succ j =>
      rw [prepend_succ,wt_odd,w,drop]
      have lo := (ok j.succ).1
      rw [Fin.val_succ] at lo
      exact Nat.sub_add_cancel (by omega)
  have unit : Sharp.IsUnitFamily Y := by
    refine ⟨fun j => by rw [wy]; exact (ok j).2,?_⟩
    rw [show Y=prependEven p X from rfl,prepend_det _ _ (first.le.trans small) u.1,
      first_ones,Nat.cast_one,one_mul,u.2]
  exact ⟨codes Y,⟨_,unit,wy,rfl⟩,2*X i+1,mem_image.mpr
    ⟨_,mem_univ _,prepend_succ p X i⟩,by omega⟩

theorem restore {a : Fin (m+1) → ℕ} (ok : a ∈ Profiles.allowed (m+1))
    (h : (fiber (drop a)).Infinite) : (fiber a).Infinite :=
  addRow ok.2 h

/-- In a word family of size n+1 the first row changes with t. -/
structure Model (n : ℕ) where
  width : ℕ
  suffix : ℕ
  fixed : Fin n → ℕ
  order : Fin (n+1) → Fin (n+1)

def Model.family (a : Model n) (t : ℕ) :=
  front a.fixed (stretch a.width a.suffix t)

def formatOK (a : Model n) (q : Fin (n+1) → ℕ) :=
  a.suffix < 2^a.width ∧
  (∀ i j, a.order i=a.order j → i=j) ∧
  (∀ i j, i ≤ j → q i ≤ q j) ∧
  (∀ i, q i < n+1) ∧
  ∀ i, wt (a.family 0 (a.order i)) = q i

/-- Check with sums of products, avoiding a determinant expansion in the kernel. -/
def rightInverse (W : Fin m → ℕ) (R : Matrix (Fin m) (Fin m) ℤ) :=
  ∀ i j, (∑ k, blockMatrix W i k * R k j) = if i=j then 1 else 0

private theorem signed {W : Fin m → ℕ} (R : Matrix (Fin m) (Fin m) ℤ) (h : rightInverse W R) :
    (blockMatrix W).det^2 = 1 := by
  have e : blockMatrix W * R = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact h i j
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_one,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
  rcases d with ⟨p,_⟩ | ⟨p,_⟩ <;> rw [p] <;> decide

theorem certified {a : Model n} {q : Fin (n+1) → ℕ} (h : formatOK a q)
    (R T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hR : rightInverse (a.family 0) R) (hT : rightInverse (a.family 2) T) :
    (fiber q).Infinite := by
  obtain ⟨width,inj,_,bound,weights⟩ := h
  let e := Equiv.ofBijective a.order
    (Finite.injective_iff_bijective.mp (show Function.Injective a.order from fun _ _ => inj _ _))
  have weight (t : ℕ) (i : Fin (n+1)) : wt ((a.family t ∘ e) i) = q i := by
    rw [← weights]
    change wt (a.family t (a.order i)) = _
    cases a.order i using Fin.cases with
    | zero => simp only [Model.family,front,Fin.cons_zero,stretch_weight width]
    | succ j => simp only [Model.family,front,Fin.cons_succ]
  have small (t : ℕ) (i : Fin (n+1)) : wt (a.family t i) < n+1 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (weight t j).trans_lt (bound j)
  have all (t : ℕ) : Sharp.IsUnitFamily (a.family t) :=
    stretch_rigidity width a.fixed (by decide : 2^0+3 ≤ (2:ℕ)^2)
      ((unit_iff_blocks _).mpr ⟨small 0,signed R hR⟩)
      ((unit_iff_blocks _).mpr ⟨small 2,signed T hT⟩) t
  apply (unbounded_iff q).mpr
  intro N
  have unit : Sharp.IsUnitFamily (a.family N ∘ e) := by
    rw [unit_iff_blocks,Large.block_permuted]
    exact ⟨fun i => (weight N i).trans_lt (bound i),((unit_iff_blocks _).mp (all N)).2⟩
  refine ⟨codes (a.family N),⟨_,unit,weight N,(Large.codes_permuted _ e).symm⟩,
    stretch a.width a.suffix N,mem_image.mpr ⟨0,mem_univ _,by simp [Model.family,front]⟩,?_⟩
  exact lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a.width)).trans (Nat.le_add_right _ _))

/-- Read the final n weights after removing k rows. -/
def endWeights (k : ℕ) (b : Fin (n+k) → ℕ) (i : Fin n) :=
  b ⟨k+i.val,by omega⟩-k

theorem terminal {k : ℕ} {q : Fin (n+k) → ℕ} (ok : q ∈ Profiles.allowed (n+k))
    (h : (fiber (endWeights (n:=n) k q)).Infinite) : (fiber q).Infinite := by
  induction k with
  | zero =>
    have e : endWeights (n:=n) 0 q = q := by funext i; simp [endWeights]
    rwa [e] at h
  | succ k ih =>
    apply restore ok
    have small : drop q ∈ Profiles.allowed (n+k) := by
      refine ⟨fun {_ _} s => Nat.sub_le_sub_right (ok.1 (Fin.succ_le_succ_iff.mpr s)) _,?_⟩
      intro i
      have t := ok.2 i.succ
      rw [Fin.val_succ] at t
      unfold drop
      omega
    have eq : endWeights (n:=n) k (drop q) = endWeights (n:=n) (k+1) q := by
      funext i
      simp only [endWeights,drop,Nat.sub_sub]
      have e : (⟨k+i.val,by omega⟩ : Fin (n+k)).succ =
          (⟨k+1+i.val,by omega⟩ : Fin (n+(k+1))) := by
        apply Fin.ext
        rw [Fin.val_succ]
        dsimp only
        omega
      rw [e,add_comm 1 k]
    exact ih small (eq.symm ▸ h)

end Rays
end WordBases
