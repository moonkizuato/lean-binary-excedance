module
public import WordBases.OddSearch
public import WordBases.OddPath

/-! Bounds for the rows in the reverse search. The cap on the
zero heights bounds both ratios to the first coefficient. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd
variable {k l : ℕ} {v p : Row}

private theorem tm {i j : ℕ} (h : i≤j) : tri i ≤ tri j := by
  induction h with
  | refl => exact le_rfl
  | step e ih =>
    rw [tri]
    exact le_add_of_le_of_nonneg ih (Int.natCast_nonneg _)

private theorem tn (i : ℕ) : 0 ≤ tri i := tm (Nat.zero_le i)

private theorem sm {i j : ℕ} (h : i≤j) : tetra i ≤ tetra j := by
  induction h with
  | refl => exact le_rfl
  | step e ih =>
    rw [tetra]
    exact le_add_of_le_of_nonneg ih (tn _)

theorem bm (h : k≤l) : capB k ≤ capB l := tm (Nat.succ_le_succ h)

theorem cn (k : ℕ) : 0 ≤ capC k :=
  add_nonneg (show 0 ≤ tetra (k+1) from sm (Nat.zero_le _)) (mul_nonneg (tn k) (tn _))

theorem cm (h : k≤l) : capC k ≤ capC l :=
  add_le_add (sm (Nat.succ_le_succ h)) (mul_le_mul (tm h) (bm h) (tn _) (tn _))

private theorem gap_first (hk : 2≤k) : (k:ℤ)+1 ≤ capB k := by
  have e := twice (k+1)
  push_cast at e
  unfold capB
  linarith only [e,mul_nonneg (show 0≤(k:ℤ)-2 by omega) (show 0≤(k:ℤ)+1 by omega)]

structure Box (k : ℕ) (v : Row) : Prop where
  pos : 1 ≤ v.1
  mid : v.1 ≤ v.2.1
  last : 0 ≤ v.2.2
  upperB : v.2.1 ≤ capB k * v.1
  upperC : v.2.2 ≤ capC k * v.1

theorem Box.raise (h : Box k v) (le : k≤l) : Box l v := by
  have e := h.pos
  exact ⟨e,h.mid,h.last,h.upperB.trans (mul_le_mul_of_nonneg_right (bm le) (by omega)),
    h.upperC.trans (mul_le_mul_of_nonneg_right (cm le) (by omega))⟩

theorem Box.step (h : Box k v) (hk : 2≤k) : Box k (gap k v) := by
  obtain ⟨a,b,c,d,e⟩ := h
  have z : (0:ℤ)≤k-1 := by omega
  have b0 : 0≤v.2.1 := by omega
  have a0 : 0≤v.1 := by omega
  have ck : (k:ℤ)+1≤tri (k+1) := gap_first hk
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [gap]
  · exact one_le_mul_of_one_le_of_one_le (by omega) a
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ck a0)
      (mul_nonneg (Int.natCast_nonneg _) b0)
  · exact add_nonneg (add_nonneg
      (mul_nonneg (show 0≤tetra (k+1) from sm (Nat.zero_le _)) a0)
      (mul_nonneg (tn k) b0)) (mul_nonneg z c)
  · have d' := mul_le_mul_of_nonneg_left d (Int.natCast_nonneg k)
    unfold capB at d' ⊢
    linarith only [d']
  · have d' := mul_le_mul_of_nonneg_left d (tn k)
    have e' := mul_le_mul_of_nonneg_left e z
    have j := mul_nonneg (cn k) a0
    unfold capC at e' j ⊢
    linarith only [d',e',j]

theorem box_of_path (h : OddPath k v) : Box k v := by
  induction h with
  | start le =>
    have b : Box 2 (3,3,1) :=
      ⟨by decide,by decide,by decide,by decide,by decide⟩
    exact b.raise le
  | step _ le old ih => exact (ih.step old.two).raise le

theorem Box.positive (h : Box k v) (a : 0 < low k p) : 0 < dot v p := by
  obtain ⟨first,b,c,d,e⟩ := h
  have pos : 0<v.1 := by omega
  have B : v.1 * min p.2.1 (p.2.1 * capB k) ≤ v.2.1*p.2.1 := by
    rcases le_total 0 p.2.1 with z|z
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) pos.le).trans
        (mul_le_mul_of_nonneg_right b z)
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) pos.le).trans
    linarith only [mul_le_mul_of_nonpos_right d z]
  have C : v.1 * min 0 (p.2.2 * capC k) ≤ v.2.2*p.2.2 := by
    rcases le_total 0 p.2.2 with z|z
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) pos.le).trans
      rw [mul_zero]
      exact mul_nonneg c z
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) pos.le).trans
    linarith only [mul_le_mul_of_nonpos_right e z]
  have m := mul_pos pos a
  unfold low at m
  unfold dot
  linarith only [m,B,C]

end FilterOdd

end WordBases.Window.Head
