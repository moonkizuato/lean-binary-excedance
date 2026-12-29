module
public import WordBases.FoldSpaceIndex

/-! At an active site the double splits fill one interval of endpoints. The two sides represent single cuts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] {i a b w x y k : ℕ}

def piece (z : K) (i a b : ℕ) (v : List ℕ) (x y : ℕ) :=
  exitWeight z i a b x y * flow z (i+1) (a+x) (b+y) v

theorem invalid (z : K) (v : List ℕ) (e : ¬(fits i a x ∧ fits i b y)) :
    piece z i a b v x y=0 := by
  rw [piece,exitWeight,ite_eq_right e,zero_mul]

theorem endpoints (z : K) (i a b : ℕ) (v : List ℕ) (h : 0<w) :
    flow z i a b (w::v)=piece z i a b v 0 w+piece z i a b v w 0+
      ∑ p ∈ range (w-1), piece z i a b v (p+1) (w-(p+1)) := by
  cases w with
  | zero => omega
  | succ w =>
    rw [flow_cons,sum_range_succ,sum_range_succ']
    simp only [Nat.sub_zero,Nat.sub_self,Nat.add_sub_cancel,piece]
    ring

theorem left_price (z : K) (b : ℕ) (v : List ℕ)
    (ha : a ≤ i) (pa : i < a+w) :
    piece z i a b v w 0=z * flow z (i+1) (a+w) b v := by
  have e : w≠0 := by omega
  simp [piece,exitWeight,inc,fits,ha,pa,e]

theorem right_price (z : K) (a : ℕ) (v : List ℕ)
    (hb : b ≤ i) (pb : i < b+w) :
    piece z i a b v 0 w=z * flow z (i+1) a (b+w) v := by
  have e : w≠0 := by omega
  simp [piece,exitWeight,inc,fits,hb,pb,e]

theorem both (z : K) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (pa : i < a+x) (pb : i < b+y) :
    piece z i a b v x y=z^2 * flow z (i+1) (a+x) (b+y) v := by
  have e : x≠0 := by omega
  have f : y≠0 := by omega
  simp [piece,exitWeight,inc,fits,ha,pa,hb,pb,e,f]

theorem active (z : K) (v : List ℕ) (ha : a ≤ i) (hb : b ≤ i)
    (eq : w=(i-a)+(i-b)+k+1) :
    flow z i a b (w::v)=
      z * flow z (i+1) a (b+w) v + z * flow z (i+1) (a+w) b v +
      z^2 * ∑ p ∈ range k, flow z (i+1) (i+p+1) (i+k-p) v := by
  rw [endpoints z _ _ _ _ (by omega : 0<w),
      right_price z _ _ hb (by omega),left_price z _ _ ha (by omega),
      show w-1=(i-a)+(k+(i-b)) by omega,sum_range_add,sum_range_add]
  rw [sum_eq_zero (s:=range (i-a)),sum_eq_zero (s:=range (i-b)),zero_add,add_zero,mul_sum]
  · congr 1
    refine sum_congr rfl (fun p hp => ?_)
    have := mem_range.mp hp
    rw [both z v ha hb (by omega) (by omega)]
    congr 2 <;> omega
  · intro p hp
    have := mem_range.mp hp
    apply invalid
    unfold fits
    omega
  · intro p hp
    have := mem_range.mp hp
    apply invalid
    unfold fits
    omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
