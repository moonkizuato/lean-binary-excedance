module
public import WordBases.Chart

/-! Mixed top triples in weights 4, 5, 5. The lower row has zero in the
highest column. After the last reduction we need either a clean suffix
of three ones or one of two explicitly oriented exceptions. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Sieve
variable {h l H k e q : ℕ} {x y z : Gaps}

def lowerRow (v : V) : V := (0,v.1,v.2.1)

private theorem lower_box (ok : cycle q h l) (box : InBox h l x y) (small : y.length = 4) :
    congruent q (lowerRow (red q (columns x))) (lowerRow (columns y)) := by
  obtain ⟨u,v,_⟩ := compatible ok box (by omega)
  exact ⟨Nat.ModEq.refl 0,(Nat.mod_modEq _ _).trans u,(Nat.mod_modEq _ _).trans v⟩

private theorem upper_box (ok : cycle q h l) (box : InBox h l x y) (small : y.length = 5) :
    congruent q (red q (columns x)) (columns y) := by
  obtain ⟨u,v,w⟩ := compatible ok box small.le
  exact ⟨(Nat.mod_modEq _ _).trans u,(Nat.mod_modEq _ _).trans v,(Nat.mod_modEq _ _).trans w⟩

private theorem mixed_test {u v w : Gaps} (ok : cycle q h l) (X : InBox h l u x)
    (Y : InBox h l v y) (Z : InBox h l w z)
    (tx : x.length = 4) (ty : y.length = 5) (tz : z.length = 5)
    (det : vol (lowerRow (columns x)) (columns y) (columns z) = 1) :
    unit q (lowerRow (red q (columns u))) (red q (columns v)) (red q (columns w)) = true := by
  obtain ⟨a,b,c⟩ := lower_box ok X tx
  obtain ⟨d,e,f⟩ := upper_box ok Y ty
  obtain ⟨g,i,j⟩ := upper_box ok Z tz
  have eq : pos (lowerRow (columns x)) (columns y) (columns z) =
      1 + neg (lowerRow (columns x)) (columns y) (columns z) := by unfold vol at det; omega
  have P := (((a.mul e).mul j).add ((b.mul f).mul g)).add ((c.mul d).mul i)
  have N := (((a.mul f).mul i).add ((b.mul d).mul j)).add ((c.mul e).mul g)
  unfold pos neg at eq
  rw [eq] at P
  have same := P.trans ((Nat.ModEq.refl 1).add N.symm)
  rw [unit,beq_iff_eq]
  simpa only [Nat.ModEq,add_assoc] using same


def gatherMix (q : ℕ) (A B C : List CheckRow) : List Entry :=
  A.flatMap fun x => B.flatMap fun y => C.filterMap fun z =>
    if unit q (lowerRow x.2) y.2 z.2 then some (x.1,y.1,z.1) else none

def advanceMix (h l H k e q : ℕ) (T : List Entry) : List Entry :=
  let f := sampled h l H k e q
  T.flatMap fun r => gatherMix q (f r.1) (f r.2.1) (f r.2.2)

def mixedData (x y z : Gaps) :=
  x.length = 4 ∧ y.length = 5 ∧ z.length = 5 ∧
    vol (lowerRow (columns x)) (columns y) (columns z) = 1

private theorem preserveMix {T : List Entry} (det : mixedData x y z)
    (kp : 0 < k) (up : H ≤ h+l*e) (per : cycle q H (l*k))
    (current : containsTriple h l T x y z) :
    containsTriple H (l*k) (advanceMix h l H k e q T) x y z := by
  obtain ⟨a,b,c,mem,bx,by',bz⟩ := current
  obtain ⟨u,mu,xu⟩ := descend_mem kp up bx
  obtain ⟨v,mv,yv⟩ := descend_mem kp up by'
  obtain ⟨w,mw,zw⟩ := descend_mem kp up bz
  obtain ⟨sx,sy,sz,d⟩ := det
  have test := mixed_test per xu yv zw sx sy sz d
  refine ⟨u,v,w,?_,xu,yv,zw⟩
  refine List.mem_flatMap.mpr ⟨(a,b,c),mem,?_⟩
  unfold gatherMix
  refine List.mem_flatMap.mpr ⟨(u,red q (columns u)),List.mem_map.mpr ⟨u,mu,rfl⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨(v,red q (columns v)),List.mem_map.mpr ⟨v,mv,rfl⟩,?_⟩
  refine List.mem_filterMap.mpr ⟨(w,red q (columns w)),List.mem_map.mpr ⟨w,mw,rfl⟩,?_⟩
  simp [test]


def startMix : List Entry := [([0,0,0,0],zeroList,zeroList)]

private theorem baseMix (det : mixedData x y z) : containsTriple 0 1 startMix x y z := by
  have a := emptyBox x
  have b := emptyBox y
  have c := emptyBox z
  rw [det.1] at a
  rw [det.2.1] at b
  rw [det.2.2.1] at c
  exact ⟨_,_,_,List.mem_singleton.mpr rfl,a,b,c⟩

def mix1 := advanceMix 0 1 1 1 1 2 startMix
def mix2 := advanceMix 1 1 1 2 0 6 mix1
def mix3 := advanceMix 1 2 1 2 0 30 mix2
def mix4 := advanceMix 1 4 4 1 1 48 mix3
def mix5 := advanceMix 4 4 4 3 0 819 mix4
def mix6 := advanceMix 4 12 4 3 0 18981 mix5
def mix7 := advanceMix 4 36 5 2 1 2336 mix6
def mix8 := advanceMix 5 72 6 2 1 1088 mix7
def mix9 := advanceMix 6 144 6 3 0 3822957 mix8
def mix10 := advanceMix 6 432 7 2 1 12416 mix9
def mix11 := advanceMix 7 864 8 2 1 28508416 mix10
def mix12 := advanceMix 8 1728 8 3 0 133209859689 mix11


def smallEntry (r : Gaps) := ∀ i ∈ r, i < 8

instance (r : Gaps) : Decidable (smallEntry r) := by unfold smallEntry; infer_instance

def pairCase (a b c : ℕ) :=
  a=39 ∧ ((b=31 ∧ (c=91 ∨ c=155)) ∨ (c=31 ∧ (b=91 ∨ b=155)))

instance (a b c : ℕ) : Decidable (pairCase a b c) := by unfold pairCase; infer_instance

def form (a b c : Gaps) :=
  (¬abnormal a ∧ ¬abnormal b ∧ ¬abnormal c) ∨
  (smallEntry a ∧ smallEntry b ∧ smallEntry c ∧ pairCase (word a) (word b) (word c))

instance (a b c : Gaps) : Decidable (form a b c) := by unfold form; infer_instance

def checkedMix := mix12.all fun t => decide (form t.1 t.2.1 t.2.2)

private theorem fix_small {a : Gaps} (box : InBox 8 5184 a x) (sa : smallEntry a) :
    x = a := by
  induction box with
  | nil => rfl
  | @cons r u a b rel _ ih =>
    have lo : r < 8 := sa _ List.mem_cons_self
    rw [ih (fun i hi => sa i (List.mem_cons_of_mem r hi))]
    rcases rel with e|⟨e,_⟩
    · rw [e]
    · omega

theorem mixed_form (checked : checkedMix = true) (bad : mixedData x y z) :
    (¬abnormal x ∧ ¬abnormal y ∧ ¬abnormal z) ∨ pairCase (word x) (word y) (word z) := by
  have h0 := baseMix bad
  have h1 : containsTriple 1 1 mix1 x y z :=
    preserveMix (H:=1) (k:=1) (e:=1) (q:=2) bad
      (by decide) (by decide) (by decide +kernel) h0
  have h2 : containsTriple 1 2 mix2 x y z :=
    preserveMix (H:=1) (k:=2) (e:=0) (q:=6) bad
      (by decide) (by decide) (by decide +kernel) h1
  have h3 : containsTriple 1 4 mix3 x y z :=
    preserveMix (H:=1) (k:=2) (e:=0) (q:=30) bad
      (by decide) (by decide) (by decide +kernel) h2
  have h4 : containsTriple 4 4 mix4 x y z :=
    preserveMix (H:=4) (k:=1) (e:=1) (q:=48) bad
      (by decide) (by decide) (by decide +kernel) h3
  have h5 : containsTriple 4 12 mix5 x y z :=
    preserveMix (H:=4) (k:=3) (e:=0) (q:=819) bad
      (by decide) (by decide) (by decide +kernel) h4
  have h6 : containsTriple 4 36 mix6 x y z :=
    preserveMix (H:=4) (k:=3) (e:=0) (q:=18981) bad
      (by decide) (by decide) (by decide +kernel) h5
  have h7 : containsTriple 5 72 mix7 x y z :=
    preserveMix (H:=5) (k:=2) (e:=1) (q:=2336) bad
      (by decide) (by decide) (by decide +kernel) h6
  have h8 : containsTriple 6 144 mix8 x y z :=
    preserveMix (H:=6) (k:=2) (e:=1) (q:=1088) bad
      (by decide) (by decide) (by decide +kernel) h7
  have h9 : containsTriple 6 432 mix9 x y z :=
    preserveMix (H:=6) (k:=3) (e:=0) (q:=3822957) bad
      (by decide) (by decide) (by decide +kernel) h8
  have h10 : containsTriple 7 864 mix10 x y z :=
    preserveMix (H:=7) (k:=2) (e:=1) (q:=12416) bad
      (by decide) (by decide) (by decide +kernel) h9
  have h11 : containsTriple 8 1728 mix11 x y z :=
    preserveMix (H:=8) (k:=2) (e:=1) (q:=28508416) bad
      (by decide) (by decide) (by decide +kernel) h10
  have h12 : containsTriple 8 5184 mix12 x y z :=
    preserveMix (H:=8) (k:=3) (e:=0) (q:=133209859689) bad
      (by decide) (by decide) (by decide +kernel) h11
  obtain ⟨a,b,c,mem,bx,by',bz⟩ := h12
  have seen : form a b c := of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  rcases seen with ⟨i,j,r⟩|⟨i,j,r,s⟩
  · refine Or.inl ⟨?_,?_,?_⟩
    · exact fun h => h (zero_prefix (by decide) bx 3 (not_not.mp i))
    · exact fun h => h (zero_prefix (by decide) by' 3 (not_not.mp j))
    · exact fun h => h (zero_prefix (by decide) bz 3 (not_not.mp r))
  · rw [fix_small bx i,fix_small by' j,fix_small bz r]
    exact Or.inr s

end Window
end WordBases
