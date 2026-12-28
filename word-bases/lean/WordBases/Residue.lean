module
public import WordBases.Certificate

/-! An executable, finite residue calculation with a proof that the reduction
cannot lose an actual signed unit determinant. -/
@[expose] public section
namespace WordBases
namespace Large
open Sieve

abbrev XYZ := ℤ × ℤ × ℤ
def point (w : Triple) : XYZ := (px w, py w, pz w)

def modulo (q : ℤ) (w : Triple) : XYZ := (px w % q, py w % q, pz w % q)

@[inline] def volume (a b c d : XYZ) : ℤ :=
  (b.1-a.1)*((c.2.1-a.2.1)*(d.2.2-a.2.2)-(d.2.1-a.2.1)*(c.2.2-a.2.2)) -
  (b.2.1-a.2.1)*((c.1-a.1)*(d.2.2-a.2.2)-(d.1-a.1)*(c.2.2-a.2.2)) +
  (b.2.2-a.2.2)*((c.1-a.1)*(d.2.1-a.2.1)-(d.1-a.1)*(c.2.1-a.2.1))

def wordBox (h l : ℕ) (r x : Triple) : Prop :=
  Covers h l r.1 x.1 ∧ Covers h l r.2.1 x.2.1 ∧ Covers h l r.2.2 x.2.2

def periodic (q : ℤ) (h l : ℕ) : Prop :=
  (2:ℤ)^(h+l) ≡ 2^h [ZMOD q] ∧ (3:ℤ)^(h+l) ≡ 3^h [ZMOD q]

instance (q : ℤ) (h l : ℕ) : Decidable (periodic q h l) := by
  unfold periodic Int.ModEq; infer_instance

def equalAt (q : ℤ) (r x : XYZ) :=
  r.1 ≡ x.1 [ZMOD q] ∧ r.2.1 ≡ x.2.1 [ZMOD q] ∧ r.2.2 ≡ x.2.2 [ZMOD q]

variable {h l H k e : ℕ} {q : ℤ} {a b c d : Triple}

theorem periodic_exp {u v : ℕ} {z : ℤ} (hp : z^(h+l) ≡ z^h [ZMOD q]) (hu : Covers h l u v) :
    z^u ≡ z^v [ZMOD q] := by
  rcases hu with rfl|⟨hle,t,rfl⟩
  · exact Int.ModEq.refl _
  induction t with
  | zero => simp [Int.ModEq]
  | succ t ih =>
    apply ih.trans
    let b := u+l*t-h
    have hx : h+b = u+l*t := by unfold b; omega
    have hy : h+l+b = u+l*(t+1) := by rw [Nat.mul_succ]; omega
    rw [← hy,← hx, pow_add _ (h+l),pow_add _ h b]
    exact hp.symm.mul (Int.ModEq.refl _)

theorem point_congr {r x : Triple} (hp : periodic q h l) (hbox : wordBox h l r x) :
    equalAt q (modulo q r) (point x) := by
  obtain ⟨h2,h3⟩ := hp
  obtain ⟨u,v,w⟩ := hbox
  have p := periodic_exp h2 u
  have a := periodic_exp h2 v
  have b := periodic_exp h3 v
  have c := periodic_exp h2 w
  have d := periodic_exp h3 w
  have t := a.mul (((Int.ModEq.refl 2).mul p).add (Int.ModEq.refl 1))
  have f : px r ≡ px x [ZMOD q] :=
    c.mul (((Int.ModEq.refl 2).mul t).add (Int.ModEq.refl 1))
  have g : py r ≡ py x [ZMOD q] :=
    d.mul (((Int.ModEq.refl 3).mul (b.mul p)).add t)
  have j : pz r ≡ pz x [ZMOD q] := by
    unfold pz
    rw [four_pow,four_pow]
    exact (c.mul c).mul (b.mul p)
  unfold Int.ModEq at f g j
  simpa only [equalAt,modulo,point,Int.ModEq,Int.emod_emod] using And.intro f (And.intro g j)

theorem volume_congr {A A' B B' C C' D D' : XYZ}
    (ha : equalAt q A A') (hb : equalAt q B B') (hc : equalAt q C C') (hd : equalAt q D D') :
    volume A B C D ≡ volume A' B' C' D' [ZMOD q] := by
  obtain ⟨x,y,z⟩ := ha
  obtain ⟨u,v,w⟩ := hb
  obtain ⟨r,s,t⟩ := hc
  obtain ⟨i,j,k⟩ := hd
  exact (((u.sub x).mul (((s.sub y).mul (k.sub z)).sub ((j.sub y).mul (t.sub z)))).sub
    ((v.sub y).mul (((r.sub x).mul (k.sub z)).sub ((i.sub x).mul (t.sub z))))).add
    ((w.sub z).mul (((r.sub x).mul (j.sub y)).sub ((i.sub x).mul (s.sub y))))

def residueTest (q : ℤ) (s : ℤ) (a b c d : Triple) : Bool :=
  (volume (modulo q a) (modulo q b) (modulo q c) (modulo q d) - s) % q == 0

theorem survives {u v w x : Triple} (hp : periodic q h l)
    (hu : wordBox h l u a) (hv : wordBox h l v b)
    (hw : wordBox h l w c) (hx : wordBox h l x d) :
    residueTest q (det4 a b c d) u v w x = true := by
  have eq := volume_congr (point_congr hp hu) (point_congr hp hv) (point_congr hp hw) (point_congr hp hx)
  have z := eq.sub (Int.ModEq.refl (det4 a b c d))
  change _ ≡ det4 a b c d - det4 a b c d [ZMOD q] at z
  rw [sub_self] at z
  unfold residueTest
  apply beq_iff_eq.mpr
  simpa only [Int.ModEq,Int.zero_emod] using z

def descendants (h l H k e : ℕ) (x : Triple) : List Triple :=
  let f := children h l H k e
  (f x.1).flatMap fun a =>
    (f x.2.1).flatMap fun b => (f x.2.2).map fun c => (a,b,c)

private theorem refines {x u : Triple}
    (hk : 0 < k) (he : H ≤ h+l*e) (hu : wordBox h l u x) :
    ∃ v ∈ descendants h l H k e u, wordBox H (l*k) v x := by
  obtain ⟨a,ma,ha⟩ := refine_cover hk he hu.1
  obtain ⟨b,mb,hb⟩ := refine_cover hk he hu.2.1
  obtain ⟨c,mc,hc⟩ := refine_cover hk he hu.2.2
  exact ⟨(a,b,c),List.mem_flatMap.mpr ⟨a,ma,List.mem_flatMap.mpr
    ⟨b,mb,List.mem_map.mpr ⟨c,mc,rfl⟩⟩⟩,ha,hb,hc⟩

abbrev Sample := Triple × XYZ

def sampled (h l H k e : ℕ) (q : ℤ) (a : Triple) : List Sample :=
  (descendants h l H k e a).map fun b => (b,modulo q b)

def combine (s q : ℤ) (extra : List ℤ) (A B C D : List Sample) : List Signed :=
  A.flatMap fun a => B.flatMap fun b => C.flatMap fun c => D.filterMap fun d =>
    if ((volume a.2 b.2 c.2 d.2 - s) % q == 0) &&
      extra.all (fun v => residueTest v s a.1 b.1 c.1 d.1) then
      some (s,a.1,b.1,c.1,d.1)
    else none

def stage (h l H k e : ℕ) (q : ℤ) (extra : List ℤ) (xs : List Signed) : List Signed :=
  let f := sampled h l H k e q
  xs.flatMap fun z =>
    combine z.1 q extra (f z.2.1) (f z.2.2.1) (f z.2.2.2.1) (f z.2.2.2.2)

/-- Signed representatives of an exact tuple. -/
def represented (h l : ℕ) (xs : List Signed) (a b c d : Triple) : Prop :=
  ∃ u v w x, (det4 a b c d,u,v,w,x) ∈ xs ∧
    wordBox h l u a ∧ wordBox h l v b ∧ wordBox h l w c ∧ wordBox h l x d

theorem next_stage {extra : List ℤ} {xs : List Signed}
    (hk : 0 < k) (he : H ≤ h+l*e)
    (hp : ∀ m ∈ q::extra, periodic m H (l*k))
    (hs : represented h l xs a b c d) :
    represented H (l*k) (stage h l H k e q extra xs) a b c d := by
  obtain ⟨r,s,t,y,mem,hr,hs,ht,hy⟩ := hs
  obtain ⟨u,mu,hu⟩ := refines hk he hr
  obtain ⟨v,mv,hv⟩ := refines hk he hs
  obtain ⟨w,mw,hw⟩ := refines hk he ht
  obtain ⟨x,mx,hx⟩ := refines hk he hy
  refine ⟨u,v,w,x,?_,hu,hv,hw,hx⟩
  have extraOK : extra.all (fun m => residueTest m (det4 a b c d) u v w x) = true :=
    List.all_eq_true.mpr fun m hm => survives (hp m (List.mem_cons_of_mem _ hm)) hu hv hw hx
  have first := survives (hp q (List.mem_cons_self ..)) hu hv hw hx
  unfold residueTest at first
  refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
  refine List.mem_flatMap.mpr ⟨(u,modulo q u),List.mem_map.mpr ⟨u,mu,rfl⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨(v,modulo q v),List.mem_map.mpr ⟨v,mv,rfl⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨(w,modulo q w),List.mem_map.mpr ⟨w,mw,rfl⟩,?_⟩
  refine List.mem_filterMap.mpr ⟨(x,modulo q x),List.mem_map.mpr ⟨x,mx,rfl⟩,?_⟩
  simp only [first,extraOK,Bool.and_self,ite_true]

end Large

end WordBases
