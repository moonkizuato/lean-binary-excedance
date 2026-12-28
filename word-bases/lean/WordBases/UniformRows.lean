module
public import WordBases.PrefixBound
public import WordBases.UniformCost
public import WordBases.IntegerCuts

/-! Extract the light rows and apply the volume estimate to the actual
word matrix, without sorting the heavy words in the witness. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Polynomial Finset
variable {n m q s K : ℕ} {c : Fin n → ℕ}

theorem light_prefix (ok : c ∈ Profiles.allowed n) (whole : Whole c)
    (few : (single 0 c).ncard ≤ K) :
    ∃ q ≤ K, q ≤ n ∧ (∀ i, i.val<q → c i<K) ∧ (∀ i, q ≤ i.val → c i+1=n) := by
  let D := univ.filter (fun i => c i + 1 < n)
  by_cases nd : D.Nonempty
  · let j := D.max' nd
    have lo : c j+1<n := (mem_filter.mp (D.max'_mem nd)).2
    have lj := (light_bound 0 ok whole j lo).trans_le few
    refine ⟨j.val+1,by have := ok.2 j; omega,j.isLt,?_,?_⟩
    · intro i h
      exact lt_of_le_of_lt (ok.1 (show i ≤ j from Nat.le_of_lt_succ h)) lj
    · intro i h
      have := ok.2 i
      by_contra ne
      have a : i ≤ j := D.le_max' i (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      omega
  refine ⟨0,Nat.zero_le _,Nat.zero_le _,fun i h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro i _
  have := ok.2 i
  by_contra ne
  exact nd ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩

def afterLight (q : ℕ) (i : Fin s) : Fin (s+q) := ⟨i.val+q,by omega⟩

private theorem tail_row {W : Fin n → ℕ} (i : Fin n)
    (w : wt (W i)+1=m+n) (sm : W i<2^(wt (W i)+1)) :
    ∃ v ≤ wt (W i), W i=letter v (wt (W i)-v) ∧
      ∀ j, backwards m W i j = ((v+1).choose (j.val+1):ℤ) := by
  obtain ⟨v,lo,e⟩ := small_letter sm
  refine ⟨v,lo,e,fun j => ?_⟩
  simp only [backwards,ordinary,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Fin.revPerm_apply]
  rw [e,Fin.val_rev]
  rw [show m+(n-(j.val+1))+1=v+(wt (W i)-v)-j.val+1 by omega,letter_coeff _ _ _ (by omega)]

theorem heavy_extraction {c : Fin (s+q) → ℕ} (ok : c ∈ Profiles.allowed (s+q))
    (front : ∀ i, i.val<q → c i<K) (tail : ∀ i, q ≤ i.val → c i+1=s+q)
    {W : Fin (s+q) → ℕ} (unit : (Tiles.diagonal m W).det^2=1)
    (w : ∀ i, wt (W i)=raised m c i) (small : ∀ x ∈ codes W, x<2^(wt x+1)) :
    ∃ k : Fin s → ℕ, Function.Injective k ∧ volume k ∣ windowCost s (s-(K-q)) q ∧
      ∀ i, W (afterLight q i)=letter (k i) (wt (W (afterLight q i))-k i) := by
  have top (i) : wt (W i)<m+(s+q) := by rw [w,raised];have := ok.2 i;omega
  have high (i : Fin s) : wt (W (afterLight q i))+1=m+(s+q) := by
    rw [w,raised, Nat.add_assoc,tail _ (by simp [afterLight])]
  have row (i : Fin s) := tail_row (m:=m) (W:=W) _ (high i)
    (small _ (mem_image_of_mem _ (mem_univ _)))
  choose k h using row
  have inj : Function.Injective k := by
    intro i j e
    have eq : wt (W (afterLight q i)) = wt (W (afterLight q j)) := by
      have := high i
      have := high j
      omega
    have same := calc
      W (afterLight q i) = _ := (h i).2.1
      _ = W (afterLight q j) := by rw [e,eq]; exact (h j).2.1.symm
    have g := unit_rows_injective unit same
    simpa only [afterLight,Fin.mk.injEq,Nat.add_right_cancel_iff,Fin.val_inj] using g
  have nz : (pascalWindow k).det ≠ 0 := by
    have a := heavy_nonsingular ((Tuple.monotone_sort k).strictMono_of_injective
      (inj.comp (Tuple.sort k).injective))
    have u : volume (k ∘ Tuple.sort k) ≠ 0 := Int.natAbs_ne_zero.mpr a
    rw [volume_perm] at u
    exact Int.natAbs_ne_zero.mp u
  refine ⟨k,inj,?_,fun i => (h i).2.1⟩
  apply heavy_dvd_nz nz (backwards m W) _ _ (backwards_unit unit top)
  · intro i j a b
    simp only [backwards,ordinary,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Fin.revPerm_apply]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (R_degree _)
    rw [w,raised,Fin.val_rev]
    have := front i a
    omega
  intro i t j eq
  rw [show t=afterLight q i from Fin.ext eq]
  exact (h i).2.2 j

end WordBases.Pieces.WindowPoly
