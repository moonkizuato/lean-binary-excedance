module
public import WordBases.Moments

/-! A finite test for replacing a whole prefix before a fixed binary suffix. -/
@[expose] public section
namespace WordBases
namespace Prefix
open Finset SequenceProofs RisingRows

variable {m s r p : ℕ}

/-- Append s digits of r. The condition r < 2^s retains initial zeros. -/
def concat (s r p : ℕ) : ℕ := 2^s*p+r

theorem weight (hr : r < 2^s) (p : ℕ) :
    wt (concat s r p) = wt p + wt r := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,concat]
  | succ s ih =>
    rw [pow_succ] at hr
    have e := ih (r:=r/2) (by omega)
    unfold concat at *
    rw [pow_succ',mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · have q : wt r = wt (r/2) := by convert wt_even (r/2) using 2; omega
      rw [show 2*(2^s*p)+r=2*(2^s*p+r/2) by omega,wt_even,e,q]
    · have q : wt r = wt (r/2)+1 := by convert wt_odd (r/2) using 2; omega
      rw [show 2*(2^s*p)+r=2*(2^s*p+r/2)+1 by omega,wt_odd,e,q,add_assoc]

theorem positive {p i : ℕ} (hi : i ≤ wt p) : 0 < B p (i+1) := by
  induction p using Nat.binaryRec generalizing i with
  | zero =>
    rw [wt_zero] at hi
    have : i=0 := by omega
    simp [this]
  | bit b p ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even] at hi
      rw [Nat.bit_false,B_even]
      exact Nat.mul_pos (Nat.succ_pos _) (ih hi)
    | true =>
      rw [Nat.bit_true,wt_odd] at hi
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.bit_true,B_odd,Nat.add_sub_cancel]
        exact Nat.add_pos_right _ (ih (i:=i) (by omega))

private def form (m : ℕ) (c : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ i ∈ range (m+1), c i * B p (i+1)

private theorem even_form (m : ℕ) (c : ℕ → ℤ) (p : ℕ) :
    form m c (2*p) = form m (fun i => c i * ((i:ℤ)+1)) p := by
  unfold form
  refine sum_congr rfl fun i _ => ?_
  rw [B_even]
  push_cast
  ring

private theorem odd_form (m : ℕ) (c : ℕ → ℤ) (p : ℕ) :
    form m c (2*p+1) = form m (fun i =>
      c i * ((i:ℤ)+1) + if i=m then 0 else c (i+1)) p := by
  unfold form
  simp only [B_odd,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    mul_add,add_mul,Finset.sum_add_distrib,mul_assoc]
  congr 1
  rw [sum_range_succ' (fun i => c i * (B p i:ℤ)),sum_range_succ
    (fun i => (if i = m then 0 else c (i+1)) * (B p (i+1):ℤ)) m]
  simp only [B_empty,Nat.cast_zero,mul_zero,add_zero,ite_true,zero_mul]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne]

private theorem suffix_form (hr : r < 2^s) (c : ℕ → ℤ) :
    ∃ b : ℕ → ℤ, ∀ p, form m c (concat s r p) = form m b p := by
  induction s generalizing c r with
  | zero =>
    have : r = 0 := by simpa using hr
    exact ⟨c,fun p => by simp [concat,this]⟩
  | succ s ih =>
    rw [pow_succ] at hr
    have less : r/2 < 2^s := by omega
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · obtain ⟨b,hb⟩ := ih less (fun i => c i * ((i:ℤ)+1))
      refine ⟨b,fun p => ?_⟩
      rw [show concat (s+1) r p = 2*concat s (r/2) p by
        unfold concat; rw [pow_succ',mul_assoc]; omega,even_form,hb]
    · obtain ⟨b,hb⟩ := ih less (fun i => c i * ((i:ℤ)+1) + if i=m then 0 else c (i+1))
      refine ⟨b,fun p => ?_⟩
      rw [show concat (s+1) r p = 2*concat s (r/2) p+1 by
        unfold concat; rw [pow_succ',mul_assoc]; omega,odd_form,hb]

private theorem volume_form (W : Fin m → ℕ) :
    ∃ c : ℕ → ℤ, ∀ p, volumeAt W p = form m c p := by
  let M := blockMatrix (front W 0)
  let c (j : ℕ) := if h : j < m+1 then
    (-1:ℤ)^j * (M.submatrix Fin.succ (Fin.succAbove ⟨j,h⟩)).det else 0
  refine ⟨c,fun p => ?_⟩
  rw [volumeAt,Matrix.det_succ_row_zero,form,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have eq : (blockMatrix (front W p)).submatrix Fin.succ j.succAbove =
      M.submatrix Fin.succ j.succAbove := by
    ext u v
    simp [M,blockMatrix,front]
  rw [eq]
  simp only [c,dite_eq_left j.isLt,Fin.eta,blockMatrix,front,Matrix.of_apply,Fin.cons_zero,M]
  ring

private theorem representation (W : Fin m → ℕ) (hr : r < 2^s) :
    ∃ c : ℕ → ℤ, ∀ p, volumeAt W (concat s r p) = form m c p := by
  obtain ⟨a,h⟩ := volume_form W
  obtain ⟨c,hc⟩ := suffix_form (m:=m) hr a
  exact ⟨c,fun p => (h _).trans (hc p)⟩

private theorem truncate {p : ℕ} (hp : wt p ≤ m) (c : ℕ → ℤ) :
    form m c p = ∑ i ∈ range (wt p+1), c i * (B p (i+1):ℤ) := by
  unfold form
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ hi
  simp only [mem_range] at hi
  rw [B_above (by omega : wt p + 1 < i+1),Nat.cast_zero,mul_zero]

private def scale (c : ℕ → ℤ) (p i : ℕ) : ℤ := c i * B p (i+1)

private theorem to_moments {p : ℕ} (hp : wt p ≤ m) (c : ℕ → ℤ) (t : ℕ) :
    form m c (2^t*p) = Moments.value (scale c p) (wt p) t := by
  rw [truncate (by rw [wt_shift]; exact hp),wt_shift,Moments.value]
  refine sum_congr rfl fun i _ => ?_
  rw [B_shift,scale]
  push_cast
  ring

private theorem replace {p : ℕ} (hp : wt p ≤ m) {c : ℕ → ℤ}
    (h : ∀ i, 0 < i → i ≤ wt p → scale c p i = 0)
    {q : ℕ} (hq : wt q ≤ wt p) : form m c q = c 0 := by
  rw [truncate (hq.trans hp),sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  · intro i hi hn
    rw [mem_range] at hi
    have zero := h i (by omega) (by omega)
    unfold scale at zero
    have pos : 0 < (B p (i+1):ℤ) := by exact_mod_cast positive (by omega : i ≤ wt p)
    rw [(mul_eq_zero.mp zero).resolve_right pos.ne',zero_mul]

/-- The family with one variable zero run between prefix p and suffix r. -/
def works (W : Fin m → ℕ) (s r p t : ℕ) :=
  Sharp.IsUnitFamily (front W (concat s r (2^t*p)))

/-- All prefixes with no more ones than p give bases, with a common
signed determinant in block coordinates. -/
def free (W : Fin m → ℕ) (s r p : ℕ) :=
  ∀ q, wt q ≤ wt p →
    Sharp.IsUnitFamily (front W (concat s r q)) ∧
    volumeAt W (concat s r q) = volumeAt W r

private theorem enough {W : Fin m → ℕ} {t : ℕ} (hr : r < 2^s)
    (w : works W s r p t) (c : ℕ → ℤ)
    (eq : ∀ p, volumeAt W (concat s r p) = form m c p)
    (h : ∀ i, 0 < i → i ≤ wt p → scale c p i = 0) : free W s r p := by
  rw [works,unit_iff_blocks] at w
  have top := w.1 0
  simp only [front,Fin.cons_zero,weight hr,wt_shift] at top
  have hp : wt p ≤ m := by omega
  have V {q : ℕ} (hq : wt q ≤ wt p) : volumeAt W (concat s r q) = c 0 := by
    rw [eq,replace hp h hq]
  have ref : volumeAt W r = c 0 := by
    simpa [concat] using V (q:=0) (by simp)
  intro q hq
  refine ⟨(unit_iff_blocks _).mpr ⟨?_,?_⟩,(V hq).trans ref.symm⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [front,Fin.cons_zero,weight hr]; omega
    | succ i => simpa [front] using w.1 i.succ
  · change (volumeAt W (concat s r q))^2 = 1
    rw [V hq,← V (q:=2^t*p) (by rw [wt_shift])]
    exact w.2

private theorem small {W : Fin m → ℕ} {t : ℕ} (hr : r < 2^s)
    (w : works W s r p t) {c : ℕ → ℤ}
    (eq : ∀ p, volumeAt W (concat s r p) = form m c p) :
    |Moments.value (scale c p) (wt p) t| ≤ 1 := by
  rw [works,unit_iff_blocks] at w
  have top := w.1 0
  simp only [front,Fin.cons_zero,weight hr,wt_shift] at top
  rw [← to_moments (by omega : wt p ≤ m),← eq]
  have z : (volumeAt W (concat s r (2^t*p)))^2 = 1 := w.2
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one,and_self,and_self] at z
  rcases z with z|z <;> rw [z] <;> decide

theorem free_all {W : Fin m → ℕ} (h : free W s r p) (t : ℕ) : works W s r p t :=
  (h (2^t*p) (by rw [wt_shift])).1

/-- An exact finite test at any starting length ≥ 2, independent of arity.
The signs at the sampled lengths need not be specified. -/
theorem window_iff (W : Fin m → ℕ) (hr : r < 2^s) (p : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (∀ j ≤ wt p, works W s r p (t+j)) ↔ free W s r p := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := representation W hr
    exact enough hr (h 0 (Nat.zero_le _)) c hc
      (Moments.window ht (fun j hj => small hr (h j hj) hc))
  · exact fun f j _ => free_all f _

/-- Infinitely many successful gap lengths imply arbitrary prefix replacement. -/
theorem infinite_iff (W : Fin m → ℕ) (hr : r < 2^s) (p : ℕ) :
    {t | works W s r p t}.Infinite ↔ free W s r p := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := representation W hr
    obtain ⟨t,ht,_⟩ := h.exists_gt 0
    exact enough hr ht c hc (Moments.unbounded (h.mono (fun _ y => small hr y hc)))
  · intro f
    exact Set.infinite_univ.mono (fun t _ => free_all f t)

/-- The lower endpoint 2 is necessary in a uniform statement. -/
theorem window_sharp :
    works ![5,6] 0 0 1 1 ∧ works ![5,6] 0 0 1 2 ∧ ¬ works ![5,6] 0 0 1 3 := by
  simp only [works,unit_iff_blocks,blockMatrix]
  decide +kernel

end Prefix
end WordBases
