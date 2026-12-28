module
public import WordBases.EdgeCount

/-! The first term beyond the initial light-node range has a missing last
coefficient. The two outer binomial terms leave a margin of at least two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

theorem band_down (d w u : ℕ) :
    band (d+1) w (u+1)=band d w (u+1)+band d w u := by
  rw [band_step,band,band,band]
  simp [add_comm]

theorem outer_weak (d w u : ℕ) (hw : 0<w) :
    d.choose u+band d w u ≤ (d+w).choose u := by
  induction d generalizing u with
  | zero =>
    by_cases z : u=0
    · simp [z,band,hw.ne']
    rw [Nat.choose_eq_zero_of_lt (show 0<u by omega),zero_add,zero_add]
    by_cases e : w=u
    · simp [band,e]
    simp only [band]
    split
    · rw [Nat.choose_eq_zero_of_lt (show 0<u-w by omega)]
      omega
    omega
  | succ d ih =>
    cases u with
    | zero => simp [band,hw.ne']
    | succ u =>
      rw [Nat.choose_succ_succ',band_down,show d+1+w=d+w+1 by omega,Nat.choose_succ_succ']
      have := ih u
      have := ih (u+1)
      omega

theorem outer_gap (hw : 2≤w) (p : 0<u) (cap : u<d+w) :
    d.choose u+band d w u+2 ≤ (d+w).choose u := by
  induction d generalizing u with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt p,band,ite_eq_right (by omega),zero_add,zero_add,zero_add]
    have := Nat.choose_pos (show u≤w by omega)
    have := Nat.choose_eq_one_iff (n:=w) (k:=u)
    omega
  | succ d ih =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.choose_succ_succ',band_down,show d+1+w=d+w+1 by omega,Nat.choose_succ_succ']
    have := outer_weak d w u (by omega)
    have := outer_weak d w (u+1) (by omega)
    by_cases z : u=0
    · have := ih (u:=u+1) (by omega) (by omega)
      omega
    have := ih (u:=u) (by omega) (by omega)
    omega

def rise (n d w u : ℕ) : ℤ := (-1:ℤ)^n * response (shifted n d w) u

theorem rise_step (n d w u : ℕ) :
    rise n d (w+1) u=rise n d w u+rise n (d+1) w u := by
  unfold rise
  rw [shifted_step,response_sub]
  ring

theorem rise_boundary (pos : 0<u) (cap : u≤n) (e : d+w=n+1) :
    rise n d w u=((n+1).choose u:ℤ)-band d w u := by
  have r := shifted_response (n:=n+1) pos (show u≤n+1 by omega) e.le
  have ext : response (shifted (n+1) d w) u=response (shifted n d w) u+
      (-1:ℤ)^(n+1)*(n+1).choose u := by
    rw [response,Fin.sum_univ_castSucc,response]
    change (∑ j : Fin n, shifted n d w j * signedNode u (j.val+1)) + _ = _
    rw [shifted,Fin.val_last,ite_eq_left (by omega),show n+1-d=w by omega,Nat.choose_self]
    simp [signedNode]
  rw [e,ext] at r
  have p := congrArg (fun z : ℤ => (-1:ℤ)^n*z) r
  simp only [mul_add,← mul_assoc,← pow_add,show n+(n+1)=2*n+1 by omega,pow_succ (-1:ℤ) (2*n),
    pow_mul,neg_sq,one_pow,one_mul,neg_mul] at p
  unfold rise
  omega

end WordBases.Pieces.WindowPoly.Edge
