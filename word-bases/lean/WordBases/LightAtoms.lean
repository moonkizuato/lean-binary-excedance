module
public import WordBases.LightGap

/-! A short zero relation forces a small jump at every pair of consecutive indices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {S T : Finset ℕ} {f : ℕ → ℤ}

def sumAt (n : ℕ) (f : ℕ → ℤ) (S : Finset ℕ) : ℤ :=
  ∑ j ∈ S, f j * (n.choose j:ℤ)

def mass (f : ℕ → ℤ) (S : Finset ℕ) := ∑ j ∈ S, (f j).natAbs

structure Atoms (n : ℕ) (f : ℕ → ℤ) (S : Finset ℕ) : Prop where
  folded : ∀ j ∈ S, 2*j≤n
  zero : sumAt n f S=0
  nonzero : ∀ T, T ⊂ S → T.Nonempty → sumAt n f T≠0

theorem extract (h : v∈S) (hi : ∀ j ∈ S, 2*j≤n) (zero : sumAt n f S=0) :
    ∃ T ⊆ S, v∈T ∧ Atoms n f T := by
  let F := S.powerset.filter (fun T => v∈T ∧ sumAt n f T=0)
  have a : S∈F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,zero⟩
  obtain ⟨T,b,minimum⟩ := exists_min_image F card ⟨S,a⟩
  obtain ⟨bt,hv,zt⟩ := mem_filter.mp b
  have ts := mem_powerset.mp bt
  refine ⟨T,ts,hv,fun j hj => hi j (ts hj),zt,?_⟩
  intro R sub r zr
  by_cases m : v∈R
  · exact (Nat.not_le_of_lt (card_lt_card sub)) (minimum R
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.1.trans ts),m,zr⟩))
  have d : T \ R ⊂ T := by
    obtain ⟨x,hx⟩ := r
    exact ⟨sdiff_subset,fun l => (mem_sdiff.mp (l (sub.1 hx))).2 hx⟩
  have z : sumAt n f (T \ R)=0 := by
    have t : sumAt n f (T \ R)+sumAt n f R=sumAt n f T := sum_sdiff sub.1
    rwa [zr,add_zero,zt] at t
  exact (Nat.not_le_of_lt (card_lt_card d)) (minimum _
    (mem_filter.mpr ⟨mem_powerset.mpr (d.1.trans ts),mem_sdiff.mpr ⟨hv,m⟩,z⟩))

theorem size_le (nz : ∀ i ∈ S, f i≠0) : #S≤mass f S := by
  calc
    _ = ∑ _i ∈ S, 1 := by simp
    _ ≤ _ := sum_le_sum fun i h => Int.natAbs_pos.mpr (nz i h)

theorem abs_le (f : ℕ → ℤ) (hi : 2*v≤n) (cap : ∀ i ∈ T, i≤v) :
    (sumAt n f T).natAbs ≤ mass f T*n.choose v := by
  unfold mass sumAt
  rw [sum_mul]
  apply le_trans (Int.natAbs_sum_le _ _)
  refine sum_le_sum (fun i h => ?_)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Triple.mono_choose (cap i h) hi)

def boost (u : ℕ) (T : Finset ℕ) := ∏ j ∈ T, j.choose u

theorem boost_pos (lo : ∀ j ∈ T, u≤j) : 0<boost u T :=
  prod_pos (fun j h => Nat.choose_pos (lo j h))

theorem factor (n : ℕ) (f : ℕ → ℤ) (lo : ∀ j ∈ T, u≤j) :
    n.choose u ∣ boost u T * (sumAt n f T).natAbs := by
  have e : (n.choose u:ℤ) ∣ (boost u T:ℤ)*sumAt n f T := by
    unfold sumAt
    rw [mul_sum]
    refine dvd_sum (fun j h => ?_)
    have d : n.choose u ∣ boost u T * n.choose j := by
      have t : n.choose u ∣ j.choose u*n.choose j := by
        rw [mul_comm,Nat.choose_mul (lo j h)]
        exact dvd_mul_right _ _
      exact t.trans (mul_dvd_mul_right (dvd_prod_of_mem (fun i => i.choose u) h) _)
    have z : (n.choose u:ℤ) ∣ (boost u T:ℤ)*(n.choose j:ℤ) := by exact_mod_cast d
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right z _
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr e

def above (S : Finset ℕ) (v : ℕ) := S.filter fun i => v < i

theorem Atoms.jump (h : Atoms n f S) (hv : v∈S) (hu : u∈above S v)
    (lo : ∀ i ∈ above S v, u ≤ i) :
    n.choose u ≤ (mass f S*boost u (above S v))*n.choose v := by
  let T := above S v
  have sub : T ⊂ S := filter_ssubset.mpr ⟨v,hv,by omega⟩
  have z := h.nonzero T sub ⟨u,hu⟩
  have e : sumAt n f (S \ T) + sumAt n f T = 0 :=
    (show sumAt n f (S \ T)+sumAt n f T=sumAt n f S from sum_sdiff sub.1).trans h.zero
  have d : (sumAt n f T).natAbs=(sumAt n f (S \ T)).natAbs := by
    rw [show sumAt n f T= -sumAt n f (S \ T) by omega,Int.natAbs_neg]
  have cap : ∀ i ∈ S \ T, i≤v := by
    intro i hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun lt => out (mem_filter.mpr ⟨mem,lt⟩))
  calc
    _ ≤ boost u T * (sumAt n f T).natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (boost_pos lo) (Int.natAbs_pos.mpr z)) (factor n f lo)
    _ ≤ boost u T * (mass f (S \ T)*n.choose v) :=
      Nat.mul_le_mul_left _ (d.le.trans (abs_le f (h.folded v hv) cap))
    _ ≤ boost u T * (mass f S*n.choose v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (sum_le_sum_of_subset sdiff_subset))
    _ = _ := by unfold T;ring

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
