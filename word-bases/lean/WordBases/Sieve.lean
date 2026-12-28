module

public import WordBases.Plane

/-! A finite modular sieve on the exponents of sparse binary words. -/
@[expose] public section

namespace WordBases
namespace Sieve

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def first (s : Quad) := pt s.1 0
def second (s : Quad) := pt 1 (s.2.1+1)
def third (s : Quad) := pt s.2.2.1 (s.2.2.2+1)

def Good (s : Quad) := UnitArea (first s) (second s) (third s)

def pass (m : ℕ) (s : Quad) : Bool :=
  let a := pos (first s) (second s) (third s)
  let b := neg (first s) (second s) (third s)
  (a % m == (b+1) % m) || (b % m == (a+1) % m)

/-- A short exponent is exact. Longer exponents may be increased by the period. -/
def Covers (h d r n : ℕ) : Prop :=
  n = r ∨ (h ≤ r ∧ ∃ t, n = r + d*t)

def Box (h d : ℕ) (r n : Quad) : Prop :=
  Covers h d r.1 n.1 ∧ Covers h d r.2.1 n.2.1 ∧
  Covers h d r.2.2.1 n.2.2.1 ∧ Covers h d r.2.2.2 n.2.2.2

/-- From cutoff h and period d to cutoff H and period d*k.
    e is an upper bound on the number of extra steps needed to reach H. -/
def children (h d H k e r : ℕ) : List ℕ :=
  if r < h then [r] else
    (List.range (k + if r < H then e else 0)).map fun i => r + d*i

def expand (h d H k e : ℕ) (s : Quad) : List Quad :=
  let f := children h d H k e
  (f s.1).flatMap fun a =>
    (f s.2.1).flatMap fun b =>
      (f s.2.2.1).flatMap fun v =>
        (f s.2.2.2).map fun c => (a,b,v,c)

def refineBoxes (h d H k e m : ℕ) (l : List Quad) : List Quad :=
  (l.flatMap (expand h d H k e)).filter (pass m)

def s0 : List Quad := [(0,0,0,0)]
def s1 := refineBoxes 0 1 4 2 4 24 s0
def s2 := refineBoxes 4 2 5 2 1 240 s1
def s3 := refineBoxes 5 4 5 3 0 65520 s2
def s4 := refineBoxes 5 12 7 4 1 432169920 s3
def s5 := refineBoxes 7 48 8 2 1 166817589120 s4

def answers : List Quad :=
  [(1,0,0,0), (1,0,2,0), (1,1,0,0), (2,0,0,0), (2,0,0,1),
   (2,0,2,0), (2,0,2,1), (3,1,2,0), (3,1,4,2), (3,3,2,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem computed : s5 = answers := by decide +kernel

theorem refine_cover {h d H k e r n : ℕ} (hk : 0 < k) (he : H ≤ h + d*e)
    (hn : Covers h d r n) :
    ∃ a ∈ children h d H k e r, Covers H (d*k) a n := by
  unfold children
  split
  · rename_i hr
    rcases hn with eq | ⟨hge,_⟩
    · exact ⟨r, by simp, Or.inl eq⟩
    · omega
  · rename_i hr
    obtain ⟨u,hu⟩ : ∃ u, n = r + d*u := by
      rcases hn with eq | ⟨_,ht⟩
      · exact ⟨0,by simpa using eq⟩
      · exact ht
    let extra := if r < H then e else 0
    have he' : H ≤ r+d*extra := by unfold extra; split <;> omega
    by_cases hsmall : u < extra
    · refine ⟨r+d*u, List.mem_map.mpr ⟨u, List.mem_range.mpr ?_,rfl⟩,Or.inl hu⟩
      change u < k+extra
      omega
    · let j := extra + (u-extra)%k
      have hj : j < k+extra := by
        have := Nat.mod_lt (u-extra) hk
        unfold j; omega
      have hje : extra ≤ j := Nat.le_add_right _ _
      refine ⟨r+d*j, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,
        Or.inr ⟨he'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hje) _), (u-extra)/k, ?_⟩⟩
      have hu' : u = j + k*((u-extra)/k) := by
        have := Nat.mod_add_div (u-extra) k
        unfold j; omega
      calc
        n = r + d*u := hu
        _ = r+d*(j + k*((u-extra)/k)) := by exact congrArg (fun u => r+d*u) hu'
        _ = _ := by ring

theorem expand_cover {h d H k e : ℕ} {s n : Quad}
    (hk : 0 < k) (he : H ≤ h + d*e) (hs : Box h d s n) :
    ∃ r ∈ expand h d H k e s, Box H (d*k) r n := by
  obtain ⟨ha,hb,hv,hc⟩ := hs
  obtain ⟨a,ma,ca⟩ := refine_cover hk he ha
  obtain ⟨b,mb,cb⟩ := refine_cover hk he hb
  obtain ⟨v,mv,cv⟩ := refine_cover hk he hv
  obtain ⟨c,mc,cc⟩ := refine_cover hk he hc
  refine ⟨(a,b,v,c), ?_, ca,cb,cv,cc⟩
  exact List.mem_flatMap.mpr ⟨a,ma,List.mem_flatMap.mpr ⟨b,mb,
    List.mem_flatMap.mpr ⟨v,mv,List.mem_map.mpr ⟨c,mc,rfl⟩⟩⟩⟩

def Stable (m h d : ℕ) : Prop :=
  0 < h ∧ 2^(h-1+d) ≡ 2^(h-1) [MOD m] ∧ 3^(h-1+d) ≡ 3^(h-1) [MOD m]

instance (m h d : ℕ) : Decidable (Stable m h d) := by unfold Stable; infer_instance

private theorem periodic_power {z m h d : ℕ} (s : z^(h+d) ≡ z^h [MOD m])
    {a : ℕ} (ha : h ≤ a) (t : ℕ) : z^(a+d*t) ≡ z^a [MOD m] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    let b := a+d*t-h
    have hx : h+b = a+d*t := by unfold b; omega
    have hy : h+d+b = a+d*(t+1) := by rw [Nat.mul_succ]; omega
    apply Nat.ModEq.trans _ ih
    rw [← hy, ← hx, pow_add _ (h+d), pow_add _ h b]
    exact s.mul_right _

theorem powCode_mod {m h d r n : ℕ} (s : Stable m h d) (p : Covers h d r n) :
    powCode r ≡ powCode n [MOD m] := by
  rcases p with rfl | ⟨hr,t,rfl⟩
  · exact Nat.ModEq.refl _
  have hh := s.1
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.succ_add, powCode, powCode]
    exact (periodic_power s.2.1 (by omega : h-1 ≤ r) t).symm

theorem shift_mod {z m h d r n : ℕ} (s : z^(h-1+d) ≡ z^(h-1) [MOD m])
    (p : Covers h d r n) : z^(r+1) ≡ z^(n+1) [MOD m] := by
  rcases p with rfl | ⟨hr,t,rfl⟩
  · exact Nat.ModEq.refl _
  rw [show r+d*t+1=r+1+d*t by omega]
  exact (periodic_power s (by omega : h-1 ≤ r+1) t).symm

def Cong (m : ℕ) (p q : Pt) : Prop :=
  p.1 ≡ q.1 [MOD m] ∧ p.2 ≡ q.2 [MOD m]

theorem pt_mod {m i j r n : ℕ} (hi : powCode i ≡ powCode j [MOD m])
    (h2 : 2^r ≡ 2^n [MOD m]) (h3 : 3^r ≡ 3^n [MOD m]) :
    Cong m (pt i r) (pt j n) :=
  ⟨((hi.mul_left 2).add_right 1).mul h2, hi.mul h3⟩

theorem test_pass {m : ℕ} {p q r P Q R : Pt} (hp : Cong m p P)
    (hq : Cong m q Q) (hr : Cong m r R) (h : UnitArea P Q R) :
    (pos p q r ≡ neg p q r + 1 [MOD m]) ∨ (neg p q r ≡ pos p q r + 1 [MOD m]) := by
  have pp : pos p q r ≡ pos P Q R [MOD m] :=
    ((hp.1.mul hr.2).add (hq.1.mul hp.2)).add (hr.1.mul hq.2)
  have nn : neg p q r ≡ neg P Q R [MOD m] :=
    ((hq.1.mul hr.2).add (hr.1.mul hp.2)).add (hp.1.mul hq.2)
  unfold UnitArea area at h
  rcases h with h|h
  · rw [show pos P Q R = neg P Q R + 1 by omega] at pp
    exact Or.inl (pp.trans (nn.symm.add_right 1))
  · rw [show neg P Q R = pos P Q R + 1 by omega] at nn
    exact Or.inr (nn.trans (pp.symm.add_right 1))

theorem box_pass {m h d : ℕ} {r n : Quad}
    (s : Stable m h d) (br : Box h d r n) (good : Good n) : pass m r = true := by
  obtain ⟨ha,hb,hv,hc⟩ := br
  have f : Cong m (first r) (first n) :=
    pt_mod (powCode_mod s ha) (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have g : Cong m (second r) (second n) :=
    pt_mod (Nat.ModEq.refl _) (shift_mod s.2.1 hb) (shift_mod s.2.2 hb)
  have t : Cong m (third r) (third n) :=
    pt_mod (powCode_mod s hv) (shift_mod s.2.1 hc) (shift_mod s.2.2 hc)
  simpa only [pass, Bool.or_eq_true, beq_iff_eq, Nat.ModEq] using test_pass f g t good

def Rep (h d : ℕ) (l : List Quad) (n : Quad) := ∃ s ∈ l, Box h d s n

theorem advance {h d H k e m : ℕ} {l : List Quad} {n : Quad}
    (hk : 0 < k) (he : H ≤ h + d*e) (hs : Stable m H (d*k))
    (good : Good n) (hr : Rep h d l n) :
    Rep H (d*k) (refineBoxes h d H k e m l) n := by
  obtain ⟨s, ms, bs⟩ := hr
  obtain ⟨r,mr,br⟩ := expand_cover hk he bs
  exact ⟨r,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,ms,mr⟩,box_pass hs br good⟩,br⟩

private theorem start (x : ℕ) : Covers 0 1 0 x :=
  Or.inr ⟨Nat.zero_le _, x, by simp⟩

theorem finish {n : Quad} (good : Good n) : Rep 8 96 answers n := by
  have h0 : Rep 0 1 s0 n := ⟨(0,0,0,0),by simp [s0],start _,start _,start _,start _⟩
  have h1 : Rep 4 2 s1 n := advance (k:=2) (e:=4) (m:=24) (by decide) (by decide) (by decide) good h0
  have h2 : Rep 5 4 s2 n := advance (k:=2) (e:=1) (m:=240) (by decide) (by decide) (by decide) good h1
  have h3 : Rep 5 12 s3 n := advance (k:=3) (e:=0) (m:=65520) (by decide) (by decide) (by decide) good h2
  have h4 : Rep 7 48 s4 n := advance (k:=4) (e:=1) (m:=432169920) (by decide) (by decide) (by decide) good h3
  have h5 : Rep 8 96 s5 n := advance (k:=2) (e:=1) (m:=166817589120) (by decide) (by decide) (by decide) good h4
  rw [← computed]
  exact h5

private theorem small_eq {a b : ℕ} (h : a < 8) (k : Covers 8 96 a b) : b = a := by
  rcases k with eq | ⟨h',_⟩
  · exact eq
  · omega

theorem complete {n : Quad} (good : Good n) : n ∈ answers := by
  obtain ⟨s,ms,a,b,v,c⟩ := finish good
  have sm : ∀ t ∈ answers, t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2.1 < 8 ∧ t.2.2.2 < 8 := by decide
  obtain ⟨ha,hb,hv,hc⟩ := sm s ms
  have he : n = s := Prod.ext (small_eq ha a)
    (Prod.ext (small_eq hb b) (Prod.ext (small_eq hv v) (small_eq hc c)))
  exact he.symm ▸ ms

end Sieve
end WordBases
