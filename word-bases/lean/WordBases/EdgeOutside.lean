module
public import WordBases.EdgeBoundary

/-! The signed response has nonnegative forward differences to the right
of its old range. No additional light node can restore a unit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

theorem rise_nonneg (pos : 0<u) (cap : u≤n) (big : n<d+w) : 0≤rise n d w u := by
  induction w generalizing d with
  | zero =>
    have z : shifted n d 0=0 := by
      funext i
      rw [shifted,ite_eq_right (show ¬ d ≤ i.val+1 by omega)]
      rfl
    simp [rise,z,response]
  | succ w ih =>
    by_cases e : d+(w+1)=n+1
    · rw [rise_boundary pos cap e]
      have h := outer_weak d (w+1) u (by omega)
      rw [e] at h
      omega
    rw [rise_step]
    exact add_nonneg (ih (by omega)) (ih (by omega))

theorem rise_margin (pos : 0<u) (cap : u≤n) (hd : d<n) (big : n<d+w) :
    (d.choose u:ℤ)+2≤rise n d w u := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases e : d+(w+1)=n+1
    · rw [rise_boundary pos cap e]
      have h := outer_gap (d:=d) (w:=w+1) (by omega) pos (by omega)
      rw [e] at h
      omega
    rw [rise_step]
    exact le_add_of_le_of_nonneg (ih (by omega)) (rise_nonneg pos cap (by omega))

theorem outside (pos : 0<u) (cap : u≤n+1) (hd : h+d=n) (big : h+1<w) :
    2 ≤ (response (fun j : Fin (n+1) => nodeRow (h,w) j.rev) u).natAbs := by
  have h1 := rise_margin (w:=w) (d:=d) pos cap (by omega) (by omega)
  have h2 : (response (shifted (n+1) d 0) u).natAbs=d.choose u := by
    rw [shifted_response pos cap (by omega),Int.natAbs_mul]
    simp [Int.natAbs_pow,band]
  rw [light_row hd,response_sub]
  unfold rise at h1
  rcases neg_one_pow_eq_or ℤ (n+1) with e|e <;> rw [e] at h1 <;>
    simp only [neg_mul,one_mul] at h1 <;> omega

theorem Omit.light_bound {y : Fin n → ℕ} (hy : Omit y u)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (lt : h<n)
    (left : ∀ j, A 0 j=nodeRow (h,w) j.rev)
    (rest : ∀ (i : Fin n) j, A i.succ j=((y i).choose (j.val+1):ℤ))
    (unit : A.det.natAbs=1) : w≤h+1 := by
  by_contra! big
  have b := mem_Icc.mp hy.mem
  rw [hy.absolute A rest,show A 0=(fun j => nodeRow (h,w) j.rev) from funext left] at unit
  have := outside b.1 b.2 (show h+(n-h)=n by omega) big
  omega

end WordBases.Pieces.WindowPoly.Edge
