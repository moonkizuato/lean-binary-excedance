module
public import WordBases.LightBoundary

/-! Uniform eventual stability of the first offset for bounded light count. The cutoff is an explicit integer. No numerical search is a premise. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {x y : Fin (k+1) → ℕ}

def cutoff (Q : ℕ) := limit (2*Q+3)

theorem score_exclusion {Q : ℕ} (h : Chain 1 (n+1) x y) (eq : n=q+(k+1))
    (few : q≤Q) (big : cutoff Q≤n) : (score n y x).natAbs≠1 := by
  intro unit
  let b := 2*Q+3
  have rad : limit b≤n := big
  have pos : 0<b := by unfold b;omega
  have high : 2*b*(b+1)≤n := (max_le_iff.mp rad).2
  have far : 2*b<n := by nlinarith
  have light := mass_err h eq
  have cost : mass (err x y) (range (n+1))+1≤b := by unfold b;omega
  obtain ⟨j,l,nz⟩ := boundary h far (by omega) unit
  let c := adjust (err x y) (score n y x)
  have z : sumAt n (collapse n c) (range (n/2+1))=0 :=
    (collapse_sum n c).trans (adjust_zero h (by omega))
  have sz : mass (collapse n c) (range (n/2+1))≤b := (collapse_mass n c).trans
    ((adjust_bound _ unit n).trans cost)
  exact nz (exclude (fun i hi => by rw [mem_range] at hi;omega)
    z sz rad (mem_range.mpr (by omega)) l)

theorem no_keys {Q : ℕ} (few : q≤Q) (big : cutoff Q≤q+(k+1)) :
    keys q k=∅ := by
  ext p
  exact iff_of_false (fun h => score_exclusion h.1 rfl few big h.2) (by simp)

theorem no_arrivals {Q : ℕ} (few : q≤Q) (big : cutoff Q≤q+(k+1)) :
    added 0 q k=∅ := by
  rw [first_list,no_keys few big,Set.image_empty]

theorem inherited_only {Q : ℕ} (few : q≤Q) (big : cutoff Q≤q+(k+1)) :
    single 1 (profile q k)=up '' single 0 (profile q k) :=
  Set.Subset.antisymm (Set.sdiff_eq_empty.mp (no_arrivals few big)) (single_lift (cap q k) 0)

theorem exact_count {Q : ℕ} (few : q≤Q) (big : cutoff Q≤q+(k+1)) :
    (single 1 (profile q k)).ncard=
      (q+2*k).choose (2*k)+k*(q+2*k-1).choose (2*k) := by
  rw [count,no_keys few big,Set.ncard_empty,add_zero]

theorem eventual (Q : ℕ) : ∃ N, ∀ q k, q≤Q → N≤q+(k+1) → added 0 q k=∅ :=
  ⟨cutoff Q,fun _ _ => no_arrivals⟩

theorem necessary {Q : ℕ} (big : cutoff Q≤q+(k+1)) (growth : (added 0 q k).Nonempty) :
    Q<q := by
  by_contra! e
  rw [no_arrivals e big] at growth
  exact Set.not_nonempty_empty growth

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
