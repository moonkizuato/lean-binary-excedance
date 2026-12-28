module

public import WordBases.Plane

/-! Five words with an arbitrarily long internal run of zeros. -/
@[expose] public section
namespace WordBases
open SequenceProofs Sharp Matrix
open SequenceProofs.Mirror

/-- The binary word 1 0^t 11. -/
def moving (t : ℕ) := 2 * (2 * 2^t + 1) + 1

def five (t : ℕ) : Fin 5 → ℕ := ![2, moving t, 13, 15, 30]

private theorem cofac (j : Fin 5) :
    (-1:ℤ)^((1:Fin 5).val+j.val) *
      ((prefixMatrix (five 0)).submatrix (1:Fin 5).succAbove j.succAbove).det =
      (![0,0,1,-7,45] : Fin 5 → ℤ) j := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  revert j
  decide +kernel

theorem det_formula (t : ℕ) :
    (prefixMatrix (five t)).det = (SequenceProofs.row (moving t) 2 : ℤ) -
      7*SequenceProofs.row (moving t) 3 + 45*SequenceProofs.row (moving t) 4 := by
  have same (i : Fin 5) (hi : i ≠ 1) : five t i = five 0 i := by
    have h : i=0 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases h with h|h|h|h <;> subst i <;> rfl
  have minor (j : Fin 5) :
      (prefixMatrix (five t)).submatrix (1:Fin 5).succAbove j.succAbove =
      (prefixMatrix (five 0)).submatrix (1:Fin 5).succAbove j.succAbove := by
    ext i k
    simp only [submatrix_apply,prefixMatrix,Sharp.sub,of_apply,rows]
    rw [same _ (Fin.succAbove_ne _ _)]
  rw [Matrix.det_succ_row _ 1]
  have f (j : Fin 5) : (-1:ℤ)^((1:Fin 5).val+j.val) *
       prefixMatrix (five t) 1 j *
       ((prefixMatrix (five t)).submatrix (1:Fin 5).succAbove j.succAbove).det =
       (![0,0,1,-7,45] : Fin 5 → ℤ) j * (SequenceProofs.row (moving t) j.val : ℤ) := by
    rw [minor, mul_right_comm, cofac]
    rfl
  simp_rw [f]
  rw [Fin.sum_univ_five]
  change (0:ℤ) * _ + 0 * _ + 1 * (SequenceProofs.row (moving t) 2 : ℤ)
    + (-7) * (SequenceProofs.row (moving t) 3 : ℤ)
    + 45 * (SequenceProofs.row (moving t) 4 : ℤ) = _
  ring

theorem moving_weight (t : ℕ) : wt (moving t) = 3 := by
  rw [moving, wt_odd, wt_odd, (single_row t).1]

theorem five_det (t : ℕ) : (prefixMatrix (five t)).det = -1 := by
  obtain ⟨hw,h0,h1⟩ := single_row t
  have hz : ∀ i, 1 < i → SequenceProofs.row (2^t) i = 0 :=
    fun i hi => row_vanish (hw.trans_lt hi)
  rw [det_formula, row_vanish (show wt (moving t) < 4 by rw [moving_weight]; decide)]
  unfold moving
  rw [row_odd_succ _ 1, row_odd_succ _ 2, row_odd_succ _ 0, row_odd_succ _ 1,
    row_odd_succ _ 2, hz 2 (by decide), hz 3 (by decide)]
  push_cast
  rw [h0,h1]
  ring

theorem five_unit (t : ℕ) : IsUnitFamily (five t) := by
  refine ⟨?_, by rw [five_det]; decide⟩
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hi with h|h|h|h|h <;> subst i
  · change wt 2 < 5
    decide +kernel
  · change wt (moving t) < 5
    rw [moving_weight]; decide
  · change wt 13 < 5
    decide +kernel
  · change wt 15 < 5
    decide +kernel
  · change wt 30 < 5
    decide +kernel

variable {m r : ℕ}

/-- Adjoin the word of r ones in the last row. -/
def top (X : Fin m → ℕ) (r : ℕ) : Fin (m+1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) X (2^r-1)

theorem remove_top (X : Fin m → ℕ) (r : ℕ) :
    removeAt (top X r) (Fin.last m) = X := by
  funext i
  simp [top, removeAt, Fin.succAbove_last_apply]

theorem top_last (X : Fin m → ℕ) (r : ℕ) :
    top X r (Fin.last m) = 2^r-1 := by simp [top]

theorem top_result {X : Fin m → ℕ} (h : IsUnitFamily X) (hr : m ≤ r) :
    MaxWeight (top X r) r ∧ G (top X r) = (Sharp.minimum (m+1) r : ℤ) := by
  have low (i : Fin (m+1)) (hi : i ≠ Fin.last m) : wt (top X r i) < m := by
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
    change wt (removeAt (top X r) (Fin.last m) a) < m
    rw [remove_top]
    exact h.1 a
  have ht : wt (top X r (Fin.last m)) = r := by rw [top_last, wt_mersenne]
  refine ⟨⟨fun i => ?_,Fin.last m,ht⟩,?_⟩
  · by_cases hi : i = Fin.last m
    · rw [hi,ht]
    exact (low _ hi).le.trans hr
  · rw [one_high hr (top_last X r) low, remove_top, h.2, mul_one]

theorem top_unit {X : Fin m → ℕ} (h : IsUnitFamily X) : IsUnitFamily (top X m) := by
  obtain ⟨w,g⟩ := top_result h (le_refl m)
  exact (equality_edge w.1).mp g

def tower : (k : ℕ) → ℕ → Fin (5+k) → ℕ
  | 0, t => five t
  | k+1, t => top (tower k t) (5+k)

theorem tower_unit (k t : ℕ) : IsUnitFamily (tower k t) := by
  induction k with
  | zero => exact five_unit t
  | succ k ih => exact top_unit ih

def codes (X : Fin m → ℕ) := Finset.univ.image X

theorem top_codes (X : Fin m → ℕ) (r n : ℕ) :
    n ∈ codes (top X r) ↔ n = 2^r-1 ∨ n ∈ codes X := by
  simp only [codes, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i = Fin.last m
    · exact Or.inl (hi ▸ top_last X r)
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
    exact Or.inr ⟨a, (congrFun (remove_top X r) a).symm⟩
  · rintro (rfl|⟨a,rfl⟩)
    · exact ⟨Fin.last m, top_last X r⟩
    · exact ⟨_,congrFun (remove_top X r) a⟩

theorem five_mark (s t : ℕ) : moving s ∈ codes (five t) ↔ s = t := by
  simp only [codes, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,h⟩
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hi with e|e|e|e|e <;> subst i
    · change 2 = 2 * (2 * 2^s + 1) + 1 at h; omega
    · change 2 * (2 * 2^t + 1) + 1 = 2 * (2 * 2^s + 1) + 1 at h
      exact (Nat.pow_right_injective (by decide : 1 < 2)) (show 2^s = 2^t by omega)
    · change 13 = 2 * (2 * 2^s + 1) + 1 at h; omega
    · change 15 = moving s at h
      have e := moving_weight s
      rw [← h,show wt 15 = 4 by decide +kernel] at e; omega
    · change 30 = 2 * (2 * 2^s + 1) + 1 at h; omega
  · rintro rfl
    exact ⟨1,rfl⟩

theorem moving_top (X : Fin m → ℕ) (hr : 4 ≤ r) (s : ℕ) :
    moving s ∈ codes (top X r) ↔ moving s ∈ codes X := by
  have hne : moving s ≠ 2^r - 1 := by
    intro h
    have e := moving_weight s
    rw [h, wt_mersenne] at e; omega
  rw [top_codes, or_iff_right hne]

theorem tower_mark (k s t : ℕ) : moving s ∈ codes (tower k t) ↔ s = t := by
  induction k with
  | zero => exact five_mark s t
  | succ k ih => rw [tower, moving_top _ (by omega), ih]

theorem tower_edge (k t : ℕ) : MaxWeight (tower k t) (4+k) ∧
    G (tower k t) = (Sharp.minimum (5+k) (4+k) : ℤ) := by
  cases k with
  | zero =>
    have h : ∀ i, wt (five t i) ≤ 4 := fun i => Nat.le_of_lt_succ ((five_unit t).1 i)
    refine ⟨⟨h,3,?_⟩, (equality_edge h).mpr (five_unit t)⟩
    change wt 15 = 4
    decide +kernel
  | succ k =>
    rw [show 4+(k+1) = 5+k by omega]
    exact top_result (tower_unit k t) le_rfl

/-- The finite sets here forget the order of the rows. -/
def bases (n : ℕ) : Set (Finset ℕ) :=
  {S | ∃ X : Fin n → ℕ, IsUnitFamily X ∧ S = codes X}

def minimizers (n r : ℕ) : Set (Finset ℕ) :=
  {S | ∃ X : Fin n → ℕ, MaxWeight X r ∧ G X = (Sharp.minimum n r : ℤ) ∧ S = codes X}

private theorem many_of_mark {U : Set (Finset ℕ)} (X : ℕ → Fin m → ℕ)
    (mark : ∀ s t, moving s ∈ codes (X t) ↔ s = t)
    (ok : ∀ t, codes (X t) ∈ U) : U.Infinite := by
  have inj : Function.Injective (fun t => codes (X t)) := by
    intro s t h
    have e : moving s ∈ codes (X s) := (mark s s).mpr rfl
    change codes (X s) = codes (X t) at h
    rw [h] at e
    exact (mark s t).mp e
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective inj)
  rintro _ ⟨t,rfl⟩
  exact ok t

theorem infinite_bases {n : ℕ} (hn : 5 ≤ n) : (bases n).Infinite := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact many_of_mark (tower k) (tower_mark k) (fun t => ⟨_,tower_unit k t,rfl⟩)

theorem infinite_edge {n : ℕ} (hn : 5 ≤ n) : (minimizers n (n-1)).Infinite := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 5+k-1 = 4+k by omega]
  exact many_of_mark (tower k) (tower_mark k) (fun t =>
    ⟨_,(tower_edge k t).1,(tower_edge k t).2,rfl⟩)

theorem infinite_high {n : ℕ} (hn : 6 ≤ n) (hr : n-1 ≤ r) :
    (minimizers n r).Infinite := by
  obtain ⟨k,e⟩ : ∃ k, n = (5+k)+1 := ⟨n-6,by omega⟩
  subst n
  have h : 5+k ≤ r := by omega
  refine many_of_mark (fun t => top (tower k t) r) ?_ ?_
  · intro s t
    rw [moving_top _ (by omega), tower_mark]
  · intro t
    obtain ⟨w,g⟩ := top_result (tower_unit k t) h
    exact ⟨_,w,g,rfl⟩

end WordBases
