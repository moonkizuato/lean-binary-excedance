module
public import WordBases.FoldSpaceSplit

/-! An endpoint ahead of the next site forces one entry to vanish. A run of zeros changes only the site index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] {i a b w n k : ℕ}

theorem forced_first (z : K) (v : List ℕ)
    (ha : a ≤ i) (pa : i < a+w) (hb : i < b) :
    flow z i a b (w::v)=z*flow z (i+1) (a+w) b v := by
  rw [flow_cons,sum_eq_single_of_mem w (mem_range.mpr (by omega)),Nat.sub_self]
  · exact left_price z b v ha pa
  intro x hx ne
  have := mem_range.mp hx
  exact invalid z v (by unfold fits;omega)

theorem forced_second (z : K) (v : List ℕ)
    (hb : b ≤ i) (pb : i < b+w) (ha : i < a) :
    flow z i a b (w::v)=z*flow z (i+1) a (b+w) v := by
  rw [flow_cons,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),Nat.sub_zero]
  · exact right_price z a v hb pb
  intro x hx ne
  exact invalid z v (by unfold fits;omega)

theorem zeros (z : K) (i a b n : ℕ) (v : List ℕ) :
    flow z i a b (List.replicate n 0 ++ v)=flow z (i+n) a b v := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,flow_zero,ih,show i+1+n=i+(n+1) by omega]

def gap (k : ℕ) (v : List ℕ) := List.replicate (k-1) 0 ++ v

theorem skip (z : K) (i a b : ℕ) (v : List ℕ) (hk : 0<k) :
    flow z (i+1) a b (gap k v)=flow z (i+k) a b v := by
  rw [gap,zeros,show i+1+(k-1)=i+k by omega]

theorem at_last (z : K) (ha : a ≤ i) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+1+1) : flow z i a b [w]=z^2 := by
  rw [active z _ ha hb e,sum_range_one]
  simp [flow_nil,show a≠i+1 by omega,show b≠i+1 by omega]

theorem twos_recur (z : K) (i : ℕ) (v : List ℕ) :
    flow z i i i (2::2::v)=
      z^2*flow z (i+1) (i+1) (i+1) (2::v)+
      2*z^2*flow z (i+2) (i+2) (i+2) v := by
  rw [active z _ (le_refl i) (le_refl i) (by omega : 2=(i-i)+(i-i)+1+1),sum_range_one,
    forced_first z _ (by omega : i ≤ i+1) (by omega : i+1 < i+2) (by omega : i+1 < i+2),
    forced_second z _ (by omega : i ≤ i+1) (by omega : i+1 < i+2) (by omega : i+1 < i+2)]
  simp only [Nat.add_zero,Nat.sub_zero]
  ring

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
