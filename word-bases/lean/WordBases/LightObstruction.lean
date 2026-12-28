module
public import WordBases.LightBand

/-! An explicit obstruction to a short relation containing a small folded index. A second bound applies when the support size is fixed and the coefficient budget is as large as the width plus two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {S : Finset ℕ} {f : ℕ → ℤ}

theorem Atoms.top (h : Atoms n f S) (mem : m∈S) (high : ∀ i ∈ S, i≤m)
    (nz : f m≠0) (small : mass f S≤b) : n+1 ≤ (b+1)*m := by
  let T := S.erase m
  have less (i) (hi : i∈T) : i<m := lt_of_le_of_ne
    (high i (mem_erase.mp hi).2) (mem_erase.mp hi).1
  have z : sumAt n f T + f m*(n.choose m:ℤ)=0 :=
    (show sumAt n f T + f m*(n.choose m:ℤ)=sumAt n f S from
      sum_erase_add S (fun i => f i*(n.choose i:ℤ)) mem).trans h.zero
  have eq : (sumAt n f T).natAbs = (f m).natAbs*n.choose m := by
    rw [show sumAt n f T= -(f m*(n.choose m:ℤ)) by omega,
      Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
  have lo : n.choose m ≤ (sumAt n f T).natAbs := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)
  have hi := h.folded m mem
  have pos : 0<m := by
    by_contra! l
    have mt : T=∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by have := less i h;omega)
    have ne : 0<n.choose m := Nat.choose_pos (by omega)
    simp [mt,sumAt] at lo
    omega
  have cmp : n.choose m ≤ b*n.choose (m-1) :=
    (lo.trans (abs_le f (by omega) (fun i hi => by have := less i hi;omega))).trans
      (Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (erase_subset m S)).trans small))
  have prod := Nat.mul_le_mul_right m cmp
  have step : n.choose m*m=n.choose (m-1)*(n-(m-1)) := by
    simpa only [Nat.sub_add_cancel pos] using Nat.choose_succ_right_eq n (m-1)
  rw [step,mul_right_comm b, mul_comm (b*m)] at prod
  have last := Nat.le_of_mul_le_mul_left prod (Nat.choose_pos (show m-1≤n by omega))
  rw [add_mul,one_mul]
  omega

theorem Atoms.jumps (h : Atoms n f S) (small : mass f S≤n+2) (v) (hv : v∈S)
    (u) (hu : u∈above S v) (low : ∀ j ∈ above S v, u≤j) :
    n.choose u≤((n+2)*boost u (above S v))*n.choose v :=
  (h.jump hv hu low).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))

def limit (b : ℕ) := max (radius b b (2*(b+1))) (2*b*(b+1))

theorem exclude (high : ∀ i ∈ S, 2*i≤n) (zero : sumAt n f S=0)
    (bound : mass f S≤b) (hn : limit b≤n) (hv : v∈S) (low : v≤b) : f v=0 := by
  by_contra nz
  let U := S.filter (fun i => f i≠0)
  have sub : U⊆S := filter_subset _ _
  have z : sumAt n f U=0 := by
    unfold sumAt U
    rw [sum_filter]
    refine Eq.trans (b:=sumAt n f S) (sum_congr rfl (fun j _ => ?_)) zero
    by_cases e : f j=0 <;> simp [e]
  obtain ⟨T,ts,ht,rel⟩ := extract (v:=v) (show v∈U from mem_filter.mpr ⟨hv,nz⟩)
    (fun i hi => high i (sub hi)) z
  have small : mass f T≤b := (sum_le_sum_of_subset (ts.trans sub)).trans bound
  have nzT (i) (hi : i∈T) := (mem_filter.mp (ts hi)).2
  have card := (size_le nzT).trans small
  obtain ⟨large,big⟩ := max_le_iff.mp hn
  obtain ⟨m,hm,mx⟩ := exists_max_image T id ⟨v,ht⟩
  have top : ∀ i∈T,i≤m := mx
  have near := rel.top hm top (nzT m hm) small
  have cap : b≤n := by nlinarith
  have close := localize rel.folded hm top card (rel.jumps (by omega)) (by omega) large ht
    ((card_le_card (filter_subset _ _)).trans card)
  have dv : m≤m-v+b := by omega
  have t := Nat.mul_le_mul_left (2*(b+1)) dv
  nlinarith

theorem Atoms.endpoint (h : Atoms n f S) (mem : m∈S) (high : ∀ i∈S,i≤m)
    (small : mass f S≤n+2) (cap : #S≤b) (hz : 0∈S) (pos : 0<m) :
    2*m<radius b b 3 := by
  by_contra! big
  have low (v) (hv : v∈S) (u) (hu : u∈above S v) (lo : ∀ j∈above S v, u≤j) :
      (2*m).choose u ≤ ((2*m+2)*boost u (above S v))*(2*m).choose v :=
    Triple.ratio_down (mem_filter.mp hu).2
      ((high u (mem_filter.mp hu).1).trans (by omega)) (h.folded m mem)
      (h.jumps small v hv u hu lo)
  have c := localize (fun i hi => Nat.mul_le_mul_left 2 (high i hi)) mem high cap low
    (by decide : 0<3) big hz ((card_le_card (filter_subset _ _)).trans cap)
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
