module
public import WordBases.NodeGrid

/-! Finite differences of a Pascal row. After the inverse Pascal transform a
one-zero word at its initial offset is supported on two translated intervals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

/-- The positive-degree coefficients of Y^d (1+Y)^w. -/
def shifted (n d w : ℕ) (j : Fin n) : ℤ :=
  if d ≤ j.val+1 then (w.choose (j.val+1-d):ℤ) else 0

/-- A translated row of binomial coefficients with zero extension. -/
def band (d w u : ℕ) : ℕ := if w ≤ u then d.choose (u-w) else 0

theorem shifted_step (n d w : ℕ) :
    shifted n (d+1) w = shifted n d (w+1) - shifted n d w := by
  funext j
  simp only [Pi.sub_apply,shifted]
  rcases lt_trichotomy d (j.val+1) with a|b|c
  · simp only [ite_eq_left (show d+1 ≤ j.val+1 by omega),ite_eq_left a.le]
    rw [show j.val+1-d=j.val+1-(d+1)+1 by omega,Nat.choose_succ_succ']
    push_cast
    ring
  · rw [b];simp
  simp [show ¬d+1 ≤ j.val+1 by omega,show ¬d ≤ j.val+1 by omega]

theorem band_step (d w u : ℕ) :
    band (d+1) w u = band d (w+1) u + band d w u := by
  unfold band
  rcases lt_trichotomy w u with h|rfl|h
  · simp only [ite_eq_left (show w+1≤u by omega),ite_eq_left h.le]
    rw [show u-w=u-(w+1)+1 by omega,Nat.choose_succ_succ']
  · simp
  simp [show ¬w+1≤u by omega,show ¬w≤u by omega]

theorem response_sub (v z : Fin n → ℤ) (u : ℕ) :
    response (v-z) u = response v u - response z u := by
  simp [response,sub_mul,sum_sub_distrib]

private theorem base_hit (pos : 0<u) (cap : u≤n) (hi : w≤n) :
    response (shifted n 0 w) u = (-1:ℤ)^w * (band 0 w u:ℤ) := by
  by_cases z : w=0
  · simp [z,response,shifted,band,Nat.choose_eq_zero_of_lt pos]
  let g : Fin n → ℕ := fun i => i.val+1
  let i : Fin n := ⟨w-1,by omega⟩
  let j : Fin n := ⟨u-1,by omega⟩
  have gi : g i=w := by unfold g i;simp only;omega
  have gj : g j=u := by unfold g j;simp only;omega
  have inj : Function.Injective g := fun a b h => Fin.ext (Nat.add_right_cancel h)
  have inv := inverse_node g (by intro r;unfold g;omega) inj
  have E := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) inv
  rw [pivot_entry,Matrix.one_apply,gj] at E
  have row : (Matrix.of fun a b : Fin n => ((g a).choose (b.val+1):ℤ)) i =
      shifted n 0 w := by funext t;simp [gi,shifted]
  rw [row] at E
  have e : response (shifted n 0 w) u = (if i=j then (1:ℤ) else 0)*(-1:ℤ)^u := by
    rw [← E,mul_assoc,← mul_pow];simp
  rw [e]
  by_cases h : w=u
  · have a : i=j := inj (by rw [gi,gj,h])
    simp [a,h,band]
  have ne : i≠j := fun e => h (gi.symm.trans ((congrArg g e).trans gj))
  have t : band 0 w u = 0 := by
    unfold band
    split
    · exact Nat.choose_eq_zero_of_lt (by omega)
    rfl
  simp [t,ne]

theorem shifted_response (pos : 0<u) (cap : u≤n) (hi : d+w≤n) :
    response (shifted n d w) u = (-1:ℤ)^(d+w) * (band d w u:ℤ) := by
  induction d generalizing w with
  | zero => simpa using base_hit pos cap (w:=w) (by omega)
  | succ d ih =>
    rw [shifted_step,response_sub,ih (by omega),ih (by omega),band_step,
      show d.succ+w=d+w+1 by omega,← Nat.add_assoc,pow_succ]
    push_cast
    ring

theorem light_row (hd : h+d=n) (w : ℕ) :
    (fun j : Fin (n+1) => nodeRow (h,w) j.rev) =
      shifted (n+1) d w - shifted (n+1) d 0 := by
  funext j
  simp only [Pi.sub_apply,nodeRow,shifted,Fin.val_rev]
  by_cases t : d ≤ j.val
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),Nat.choose_eq_zero_of_lt (show 0<j.val+1-d by omega),
      show h+1-(n+1-(j.val+1))=j.val+1-d by omega]
    simp
  rw [ite_eq_right (by omega)]
  by_cases a : d=j.val+1
  · simp [a]
  simp [show ¬d≤j.val+1 by omega]

def score (d w u : ℕ) : ℤ := (-1:ℤ)^w * (band d w u:ℤ) - d.choose u

theorem light_response (hd : h+d=n) (hi : w≤h+1) (pos : 0<u) (cap : u≤n+1) :
    response (fun j : Fin (n+1) => nodeRow (h,w) j.rev) u =
      (-1:ℤ)^d * score d w u := by
  rw [light_row hd,response_sub,shifted_response pos cap (by omega),
    shifted_response pos cap (by omega),pow_add]
  simp [score,band,mul_sub,mul_assoc]

end WordBases.Pieces.WindowPoly.Edge
