module
public import WordBases.TopGaps

/-! A finite sieve for a unit triple with at least one zero after the
third, fourth or fifth one of its first word. -/
@[expose] public section
namespace WordBases
namespace Window
open Sieve
variable {h l H k e q : ℕ} {x y z : Gaps}

abbrev Entry := Gaps × Gaps × Gaps
abbrev CheckRow := Gaps × V

def descend (h l H k e : ℕ) : Gaps → List Gaps
  | [] => [[]]
  | a::r => (children h l H k e a).flatMap fun j =>
      (descend h l H k e r).map fun w => j::w

theorem descend_mem {r : Gaps} (pos : 0 < k) (up : H ≤ h+l*e)
    (a : InBox h l r x) :
    ∃ u ∈ descend h l H k e r, InBox H (l*k) u x := by
  induction a with
  | nil => exact ⟨[],by simp [descend],List.Forall₂.nil⟩
  | cons rel _ ih =>
    obtain ⟨i,hi,c⟩ := refine_cover pos up rel
    obtain ⟨row,t,d⟩ := ih
    exact ⟨i::row,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨row,t,rfl⟩⟩,
      List.Forall₂.cons c d⟩

theorem zero_prefix {r : Gaps} (p : 0 < H) (box : InBox H l r x)
    (s : ℕ) (clean : r.take s = List.replicate s 0) : x.take s = List.replicate s 0 := by
  induction box generalizing s with
  | nil => exact clean
  | @cons a b r t ab _ ih =>
    cases s with
    | zero => rfl
    | succ s =>
      simp only [List.take_succ_cons,List.replicate_succ,List.cons.injEq] at clean ⊢
      exact ⟨by rcases ab with e|⟨e,_⟩ <;> have := clean.1 <;> omega,ih s clean.2⟩

def abnormal (x : Gaps) : Prop := x.take 3 ≠ [0,0,0]

instance (x : Gaps) : Decidable (abnormal x) := by unfold abnormal; infer_instance

def sampled (h l H k e q : ℕ) (u : Gaps) : List CheckRow :=
  (descend h l H k e u).map fun x => (x,red q (columns x))

def gather (q : ℕ) (A B C : List CheckRow) : List Entry :=
  (A.filter (fun x => decide (abnormal x.1))).flatMap fun x =>
    B.flatMap fun y =>
      C.filterMap fun z =>
        if unit q x.2 y.2 z.2 then some (x.1,y.1,z.1) else none

def advance (h l H k e q : ℕ) (T : List Entry) : List Entry :=
  let f := sampled h l H k e q
  T.flatMap fun r => gather q (f r.1) (f r.2.1) (f r.2.2)

/-- Exact data that would defeat the stripping assertion. -/
def violates (x y z : Gaps) : Prop :=
  x.length = 5 ∧ y.length = 5 ∧ z.length = 5 ∧ abnormal x ∧
    vol (columns x) (columns y) (columns z) = 1

def containsTriple (h l : ℕ) (T : List Entry) (x y z : Gaps) : Prop :=
  ∃ a b c, (a,b,c) ∈ T ∧ InBox h l a x ∧ InBox h l b y ∧ InBox h l c z

theorem preserve {T : List Entry} (det : violates x y z)
    (kp : 0 < k) (hp : 0 < H) (up : H ≤ h+l*e) (per : cycle q H (l*k))
    (current : containsTriple h l T x y z) :
    containsTriple H (l*k) (advance h l H k e q T) x y z := by
  obtain ⟨a,b,c,mem,bx,by',bz⟩ := current
  obtain ⟨u,mu,xu⟩ := descend_mem kp up bx
  obtain ⟨v,mv,yv⟩ := descend_mem kp up by'
  obtain ⟨w,mw,zw⟩ := descend_mem kp up bz
  obtain ⟨sx,sy,sz,bad,d⟩ := det
  have wild : abnormal u := fun hu => bad (zero_prefix hp xu 3 hu)
  have test := safe_test per xu yv zw sx sy sz d
  refine ⟨u,v,w,?_,xu,yv,zw⟩
  refine List.mem_flatMap.mpr ⟨(a,b,c),mem,?_⟩
  unfold gather
  refine List.mem_flatMap.mpr ⟨(u,red q (columns u)),List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨u,mu,rfl⟩,decide_eq_true wild⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨(v,red q (columns v)),List.mem_map.mpr ⟨v,mv,rfl⟩,?_⟩
  refine List.mem_filterMap.mpr ⟨(w,red q (columns w)),List.mem_map.mpr ⟨w,mw,rfl⟩,?_⟩
  simp [test]

def zeroList : Gaps := [0,0,0,0,0]
def initial : List Entry := [(zeroList,zeroList,zeroList)]

theorem emptyBox (r : Gaps) : InBox 0 1 (List.replicate r.length 0) r := by
  induction r with
  | nil => exact List.Forall₂.nil
  | cons a r ih =>
    rw [List.length_cons,List.replicate_succ]
    exact List.Forall₂.cons (Or.inr ⟨le_rfl,a,by simp⟩) ih

theorem firstBox (det : violates x y z) : containsTriple 0 1 initial x y z := by
  have each (u : Gaps) (s : u.length = 5) : InBox 0 1 zeroList u := by
    have d := emptyBox u
    rw [s] at d
    exact d
  exact ⟨_,_,_,List.mem_singleton.mpr rfl,each _ det.1,each _ det.2.1,each _ det.2.2.1⟩

end Window
end WordBases
