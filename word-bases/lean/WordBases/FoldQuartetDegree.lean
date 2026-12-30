module
public import WordBases.FoldQuartetEntry

/-! The mixed term costs one power of the activity per exceptional cut, plus a controlled spill from the end. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}
variable {E : State → State → Prop} [DecidableRel E] {P : State → Prop} [DecidablePred P]

theorem Channel.degree (ch : Channel i E P) {G : Finset State}
    (sub : G ⊆ antidiagonal s) (p : State) :
    #{q ∈ G | E p q} ≤ 2 :=
  (card_le_card (filter_subset_filter _ sub)).trans (ch.src p s)

theorem Channel.volume (ch : Channel i E P) {G : Finset State}
    (sub : G ⊆ antidiagonal s) (a : ℕ) (g : State → ℝ) (f : State → ℝ)
    (pos : ∀ p ∈ antidiagonal a, 0 ≤ f p)
    (b : ∀ p ∈ antidiagonal a, ∀ q ∈ G, E p q → g p ≤ f p) :
    (∑ q ∈ G, ∑ p ∈ antidiagonal a with E p q, g p) ≤
      2 * ∑ p ∈ antidiagonal a, f p := by
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter]
  refine le_trans (sum_le_card_nsmul _ _ (f p) ?_) ?_
  · intro q hq
    exact b p hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ch.degree sub p) (pos p hp)

theorem Channel.gross (ch : Channel i E P) (hz : 0 < z) (ha : 0 < a) (l : ℕ)
    {G : Finset State} (sub : G ⊆ antidiagonal s) :
    (∑ q ∈ G, single z l a E q) ≤ 2*rate z a := by
  rw [← border_sum z ha]
  apply ch.volume sub a _ _ (fun _ _ => border_nn hz ..)
  intro p hp q _ _
  exact border_le hz (by rwa [mem_antidiagonal.mp hp]) l

theorem Channel.exterior (ch : Channel i E P) (hz : 0 < z) (low : z ≤ 1)
    (ha : 0 < a) (l : ℕ) {G : Finset State} (sub : G ⊆ antidiagonal s)
    (g : ∀ q ∈ G, P q) :
    (∑ q ∈ G, single z l a E q) ≤ 4*(rate z i-entry z l i a) := by
  have t : (∑ q ∈ G, single z l a E q) ≤ 2*fringe z i a := by
    unfold fringe
    apply ch.volume sub a _ _ (fun _ _ => ite_nonneg (border_nn hz ..) le_rfl)
    intro p hp q hq e
    have b : SparseEnds.outside i p := ⟨fun d => (ch.flip e).mp d (g q hq),ch.side e⟩
    rw [ite_eq_left b]
    exact border_le hz (by rwa [mem_antidiagonal.mp hp]) l
  linarith only [t,fringe_cost hz low ha l i]

theorem Channel.mixed (ch : Channel i E P) (hz : 0 < z) (low : z ≤ 1)
    (ha : 0 < a) (l : ℕ) {G : Finset State} (sub : G ⊆ antidiagonal s) :
    (∑ q ∈ G, single z l a E q) ≤
      4*(rate z i-entry z l i a) + (#{q ∈ G | ¬P q}:ℝ)*z := by
  rw [← sum_filter_add_sum_filter_not G P]
  refine add_le_add (ch.exterior hz low ha l ((filter_subset ..).trans sub)
    (fun _ h => (mem_filter.mp h).2)) ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ h => ch.one hz low ha l (mem_filter.mp h).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
