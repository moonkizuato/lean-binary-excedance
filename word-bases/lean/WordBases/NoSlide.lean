module
public import WordBases.Thirty

/-! A six-term determinant in the three highest block columns. The fixed
height-seven obstruction propagates to smaller heights by appending ones. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows
variable {a x y : V} {h s r m n : ℕ}

def pos (a x y : V) :=
  a.1*x.2.1*y.2.2 + a.2.1*x.2.2*y.1 + a.2.2*x.1*y.2.1
def neg (a x y : V) :=
  a.1*x.2.2*y.2.1 + a.2.1*x.1*y.2.2 + a.2.2*x.2.1*y.1
def vol (a x y : V) : ℤ := (pos a x y : ℤ) - neg a x y
def minor (h r m n : ℕ) : ℤ := vol (rowAt h r) (rowAt h m) (rowAt h n)

theorem minor_matrix (h r m n : ℕ) :
    minor h r m n =
    Matrix.det (!![(B r (h+1):ℤ), B r h, B r (h-1);
                   B m (h+1), B m h, B m (h-1);
                   B n (h+1), B n h, B n (h-1)]) := by
  rw [Matrix.det_fin_three]
  simp [minor,rowAt,vol,pos,neg]
  ring

private theorem balance (eq : vol a x y = 1) : pos a x y = 1 + neg a x y := by
  unfold vol at eq
  omega

private theorem good (eq : vol a x y = 1) : live (red 30 a) = true := by
  apply (gcdTest _).mpr
  intro d e p q z
  simp only [red,Nat.dvd_mod_iff e] at p q z
  have l : d ∣ pos a x y := dvd_add (dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left p _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _)
  have k : d ∣ neg a x y := dvd_add (dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left p _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _)
  rw [balance eq] at l
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left k).mpr l)

private theorem cyclic (eq : vol a x y = 1) : vol x y a = 1 := by
  rw [← eq]
  unfold vol pos neg
  push_cast
  ring

private theorem reduce (q : ℕ) (eq : vol a x y = 1) :
    unit q (red q a) (red q x) (red q y) = true := by
  have tr (i j k : ℕ) : i%q*(j%q)*(k%q) ≡ i*j*k [MOD q] :=
    ((Nat.mod_modEq i q).mul (Nat.mod_modEq j q)).mul (Nat.mod_modEq k q)
  have P : pos (red q a) (red q x) (red q y) ≡ pos a x y [MOD q] :=
    ((tr _ _ _).add (tr _ _ _)).add (tr _ _ _)
  have N : neg (red q a) (red q x) (red q y) ≡ neg a x y [MOD q] :=
    ((tr _ _ _).add (tr _ _ _)).add (tr _ _ _)
  rw [balance eq] at P
  have same := P.trans ((Nat.ModEq.refl 1).add N.symm)
  rw [unit,beq_iff_eq]
  simpa only [Nat.ModEq,pos,neg,add_assoc] using same

private theorem project_red (v : V) : project (red 30 v) = red 6 v := by
  simp only [project,red,Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 30)]

private theorem seven (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r = 6) (wm : wt m = 7) (wn : wt n = 7)
    (e : minor 7 r m n = 1) (f : minor 7 (2^s+r) m n = 1) : False := by
  have u : live (state 7 r) = true := good e
  have v : live (state 7 (2^s+r)) = true := good f
  have x : live (state 7 m) = true := good (cyclic e)
  have y : live (state 7 n) = true := good (cyclic (cyclic e))
  have p := pair_mem bound width (by rw [wr]; exact u) (by rw [wr]; exact v)
  have q := high_mem m (by rw [wm]; exact x)
  have t := high_mem n (by rw [wn]; exact y)
  rw [wr] at p
  rw [wm] at q
  rw [wn] at t
  apply exclusion p q t _ _ (reduce 30 e) (reduce 30 f)
  · simp only [state,project_red]
    exact reduce 6 e
  · simp only [state,project_red]
    exact reduce 6 f

private theorem extend (h : ℕ) (r : ℕ) (w : wt r ≤ h) :
    rowAt (h+1) (2*r+1) =
      ((rowAt h r).1,(h+1)*(rowAt h r).1+(rowAt h r).2.1,
       h*(rowAt h r).2.1+(rowAt h r).2.2) := by
  simp only [rowAt,B_odd,B_above (by omega : wt r+1<h+1+1),Nat.add_sub_cancel,
    mul_zero,zero_add]

theorem minor_append (u : wt r ≤ h) (v : wt m ≤ h) (w : wt n ≤ h) :
    minor (h+1) (2*r+1) (2*m+1) (2*n+1) = minor h r m n := by
  rw [minor,extend _ _ u,extend _ _ v,extend _ _ w,minor]
  simp only [vol,pos,neg]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
private theorem ascend (k : ℕ) (height : h + k = 7)
    (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (e : minor h r m n = 1) (f : minor h (2^s+r) m n = 1) : False := by
  induction k generalizing h s r m n with
  | zero =>
    have : h=7 := by omega
    rw [this] at wr wm wn e f
    exact seven bound width (by omega) wm wn e f
  | succ k ih =>
    have hw : wt (2^s+r) = h := by simpa [stretch,wr] using stretch_weight bound 0
    by_cases hz : s=0
    · subst s
      have hr : r = 0 := by simpa using bound
      subst r
      have : h=1 := by simpa using wr.symm
      rw [this] at e
      -- All weight-one rows have zero in the third position.
      simp [minor,vol,pos,neg,rowAt,B_empty] at e
    · apply ih (h:=h+1) (s:=s+1) (r:=2*r+1) (m:=2*m+1) (n:=2*n+1) (by omega)
      · rw [pow_succ]; omega
      · right; rw [pow_succ]; omega
      · rw [wt_odd,wr]
      · rw [wt_odd,wm]
      · rw [wt_odd,wn]
      · exact (minor_append (by omega : wt r ≤ h) wm.le wn.le).trans e
      · rw [pow_succ',← add_assoc,← mul_add]
        exact (minor_append hw.le wm.le wn.le).trans f

/-- At weight at most seven a single leading one cannot be erased while
preserving a signed unit on the last three columns of three equal weights. -/
theorem no_slide (height : h ≤ 7) (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h)
    (u : (minor h r m n)^2 = 1) (e : minor h (2^s+r) m n = minor h r m n) :
    False := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u
  rcases u with ⟨p,_⟩|⟨p,_⟩
  · exact ascend (7-h) (by omega) bound width wr wm wn p (e.trans p)
  · have swap (x : ℕ) : minor h x n m = -minor h x m n := by
      unfold minor vol pos neg
      push_cast
      ring
    apply ascend (7-h) (by omega) bound width wr wn wm
    · rw [swap,p,neg_neg]
    · rw [swap,e,p,neg_neg]

theorem minor_stretch (bound : r < 2^s) (h m n t : ℕ) :
    minor h (stretch s r t) m n =
      (2:ℤ)^t * minor h (2^s+r) m n + (1-(2:ℤ)^t)*minor h r m n := by
  unfold minor vol pos neg rowAt
  push_cast
  simp only [stretch_row bound]
  ring

/-- The first gap can never vary through infinitely many unit determinants.
The width of the remaining word is taken without leading zeros. -/
theorem finite_first_gap (height : h ≤ 7) (bound : r < 2^s)
    (width : s=0 ∨ 2^s ≤ 2*r) (wr : wt r+1 = h) (wm : wt m = h) (wn : wt n = h) :
    {t : ℕ | (minor h (stretch s r t) m n)^2 = 1}.Finite := by
  by_cases e : minor h (2^s+r) m n = minor h r m n
  · apply (Set.finite_empty).subset
    intro t ht
    change (minor h (stretch s r t) m n)^2 = 1 at ht
    rw [minor_stretch bound,e,show (2:ℤ)^t * minor h r m n +
        (1-(2:ℤ)^t)*minor h r m n = minor h r m n by ring] at ht
    exact (no_slide height bound width wr wm wn ht e).elim
  · let f (t : ℕ) := minor h (stretch s r t) m n
    have inj : Function.Injective f := by
      intro i j he
      unfold f at he
      rw [minor_stretch bound,minor_stretch bound] at he
      have z : ((2:ℤ)^i-(2:ℤ)^j)*(minor h (2^s+r) m n-minor h r m n) = 0 := by
        calc
          _ = ((2:ℤ)^i * minor h (2^s+r) m n + (1-(2:ℤ)^i)*minor h r m n) -
              ((2:ℤ)^j * minor h (2^s+r) m n + (1-(2:ℤ)^j)*minor h r m n) := by ring
          _ = 0 := sub_eq_zero.mpr he
      have pow := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr e))
      exact (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective pow
    refine Set.Finite.of_injOn (f:=f) (t:={1,-1}) ?_ inj.injOn (by simp)
    intro t ht
    change (f t)^2=1 at ht
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

end Window
end WordBases
