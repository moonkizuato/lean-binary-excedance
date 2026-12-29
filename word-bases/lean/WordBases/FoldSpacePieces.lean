module
public import WordBases.FoldSpacePeriod

/-! Two single cuts in consecutive positions of the support return to a normal state. A double cut has k normal successors. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z : K} {i a b w k m : ℕ}

theorem center_lower {v : List ℕ} {c : K}
    (h : ∀ i a b, normal i k a b → c ≤ flow z i a b v) (i : ℕ) :
    (k : K)*z^2*c ≤ z^2 * ∑ p ∈ range k, flow z (i+k) (i+p+1) (i+k-p) v := by
  have e : (k : K)*c = ∑ _p ∈ range k, c := by simp
  rw [mul_comm (k : K),mul_assoc,e]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun p hp =>
    h _ _ _ (normal.step (mem_range.mp hp) i))) (sq_nonneg _)

theorem start_lower (hz : 0≤z) (hk : 0<k) (ha : a ≤ i) (hb : b ≤ i)
    (eq : w=(i-a)+(i-b)+k+1) {v : List ℕ} {c : K}
    (h : ∀ i a b, normal i k a b → c ≤ flow z i a b v) :
    (k : K)*z^2*c ≤ flow z i a b (w::gap k v) := by
  rw [gap_active z _ hk ha hb eq]
  refine (center_lower h i).trans (le_add_of_nonneg_left ?_)
  exact add_nonneg (mul_nonneg hz (flow_nn hz ..)) (mul_nonneg hz (flow_nn hz ..))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem twins (z : K) (v : List ℕ) (hk : 0<k) (h : normal i k a b) :
    z*flow z (i+k) a (b+2*k) (2*k :: gap k v)+
    z*flow z (i+k) (a+2*k) b (2*k :: gap k v) =
      2*z^2*flow z (i+k+k) (a+2*k) (b+2*k) v := by
  unfold normal at h
  rw [forced_first z _ (by omega : a ≤ i+k) (by omega : i+k<a+2*k) (by omega),
      forced_second z _ (by omega : b ≤ i+k) (by omega : i+k<b+2*k) (by omega),
      skip _ _ _ _ _ hk]
  ring

theorem inside_lower (hz : 0≤z) (hk : 0<k) (m i a b : ℕ) (h : normal i k a b) :
    z^2*blocks z k m ≤ flow z i a b (inside k m) := by
  induction m using Nat.twoStepInduction generalizing i a b with
  | zero => rw [inside,at_last _ h.1 h.2.1 h.last,blocks,mul_one]
  | one =>
    rw [inside,blocks,mul_comm]
    refine start_lower hz hk h.1 h.2.1 h.split (fun i a b g => ?_)
    rw [inside,at_last _ g.1 g.2.1 g.last]
  | more m f g =>
    rw [inside,gap_active _ _ hk h.1 h.2.1 h.split]
    have e := twins z (inside k m) hk h
    rw [← inside] at e
    rw [e,blocks]
    have x := mul_le_mul_of_nonneg_left (f _ _ _ h.pair) (by positivity : (0:K) ≤ 2*z^2)
    have y := center_lower g i
    exact le_trans (le_of_eq (by ring)) (add_le_add x y)

theorem periodic_lower (hz : 0≤z) (hk : 0<k) (m : ℕ) :
    (k : K)*z^4*blocks z k m ≤ mass z (periodic k m) := by
  rw [mass_flow,periodic]
  refine le_trans ?_ (start_lower hz hk (le_refl 0) (le_refl 0)
    (by omega : k+1=(0-0)+(0-0)+k+1) (inside_lower hz hk m))
  exact le_of_eq (by ring)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
