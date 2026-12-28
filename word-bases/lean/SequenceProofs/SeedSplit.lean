module

public import SequenceProofs.PrefixFlow

/-!
# Splitting paths at the first departure from the edge

One step applied to an edge seed leaves the next seed, plus a copy
of the step with the highest bit removed. Cross-multiplication keeps
the proof entirely in the naturals.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

theorem step_linear {a b : ℕ} {u v d : ℕ → ℕ}
    (h : ∀ r, a * u r = a * v r + b * d r) (bit r : ℕ) :
    a * step bit u r = a * step bit v r + b * step bit d r := by
  by_cases hb : bit = 1
  · cases r with
    | zero => simpa [hb, step, addOne] using h 0
    | succ r =>
      simp only [step, hb, ite_true, addOne]
      rw [mul_add, mul_left_comm a, h, h]
      ring
  · simp only [step, ite_eq_right hb, addZero, addOne]
    rw [mul_left_comm a, mul_add a, mul_left_comm a, h, h]
    ring

theorem travel_linear {a b : ℕ} {u v d : ℕ → ℕ}
    (h : ∀ r, a * u r = a * v r + b * d r) (w n r : ℕ) :
    a * travel w n u r = a * travel w n v r + b * travel w n d r := by
  induction w generalizing n r with
  | zero => exact h r
  | succ w ih => exact step_linear (ih (n/2)) (n%2) r

theorem seed_split {u v : ℕ} (h : wt u = wt v + 1) (b r : ℕ) (hb : b < 2) :
    a341392 v * step b (seed u) r =
      a341392 v * seed (2*u+b) r +
        (wt u+1) * a341392 u * seed (2*v+b) r := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · simp only [step, zero_ne_one, ite_false, addZero, addOne, seed, add_zero, wt_even,
      edge_even, h]
    by_cases h1 : r = wt v
    · subst r
      simp
      ring
    · by_cases h2 : r = wt v+1
      · subst r
        simp
      · simp [h1, h2]
  · cases r with
    | zero =>
      simp [step, addOne, seed, h]
    | succ r =>
      simp only [step, ite_true, addOne, seed, wt_odd, edge_odd, h,
        Nat.succ.injEq]
      by_cases h1 : r = wt v
      · subst r
        simp
        ring
      · by_cases h2 : r = wt v+1
        · subst r
          simp
        · simp [h1, h2]

theorem wt_top {k v : ℕ} (h : v < 2^k) : wt (2^k+v) = wt v + 1 := by
  rw [wt, top_support h, card_insert_of_notMem (notMem_mono (support_subset h) notMem_range_self)]
  rfl

theorem flow_first {w x : ℕ} (hx : x < 2^w) (r : ℕ) :
    flow (w+1) (2^w+x) 0 r = flow (w+1) (2^w+x) 1 r + flow w x 0 r := by
  have h1 : pref (w+1) (2^w+x) 1 = 1 := by
    rw [pref_top (Nat.zero_le _), pref_zero hx, pow_zero, add_zero]
  have he : ∀ i, 1 * step 1 (seed 0) i = 1 * seed 1 i + 1 * seed 0 i := by
    have hw : wt 1 = 1 := by simpa using wt_odd 0
    have hA : a341392 1 = 1 := by simpa [edge_zero] using edge_odd 0
    intro i
    rcases i with _|_|i <;> simp [step, addOne, seed, hw, edge_zero, hA]
  have hp : 2^w+x < 2^(w+1) := by rw [pow_succ]; omega
  rw [flow, flow, flow, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
    ite_eq_left (by omega : 1 ≤ w+1), pref_zero hp, h1, pref_zero hx,
    Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel, travel_first]
  have ht : (2^w+x)/2^w = 1 := h1
  rw [ht, Nat.mod_eq_of_lt (by decide : 1 < 2), travel_lower (le_refl w),
    travel_lower (le_refl w)]
  simpa only [one_mul] using travel_linear he w x r

theorem flow_split {w x k : ℕ} (hx : x < 2^w) (hk : k < w) (r : ℕ) :
    let v := pref w x k
    let u := 2^k+v
    a341392 v * flow (w+1) (2^w+x) (k+1) r =
      a341392 v * flow (w+1) (2^w+x) (k+2) r +
        (wt u+1) * a341392 u * flow w x (k+1) r := by
  let b := pref w x (k+1)%2
  let v := pref w x k
  let u := 2^k+v
  have h : wt u = wt v + 1 := wt_top (pref_lt hx hk.le)
  have hv : pref w x (k+1) = 2*v+b := pref_extend hk x
  have hu : pref (w+1) (2^w+x) (k+2) = 2*u+b := by
    rw [pref_top hk, hv, pow_succ']
    unfold u
    ring
  have hx' : pref (w+1) (2^w+x) (k+1) = u := pref_top hk.le x
  have hf : w+1-(k+1) = w-(k+1)+1 := by omega
  have he : x/2^(w-(k+1))%2 = b := rfl
  dsimp only
  rw [flow, flow, flow, ite_eq_left (by omega : k+1 ≤ w+1),
    ite_eq_left (by omega : k+2 ≤ w+1), ite_eq_left (show k+1 ≤ w from hk), hu, hx', hv, hf,
    show w+1-(k+2) = w-(k+1) by omega,
    travel_lower (by omega : w-(k+1)+1 ≤ w), travel_first, he,
    travel_lower (Nat.sub_le w (k+1))]
  exact travel_linear (fun i => seed_split h b i (Nat.mod_lt _ (by decide))) _ _ _

end Tags
end SequenceProofs
