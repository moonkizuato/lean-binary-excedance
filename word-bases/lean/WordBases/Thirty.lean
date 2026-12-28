module
public import WordBases.Window

/-! A two-stage residue certificate. Two projected determinants would both
be 1 modulo six. This leaves five possible residues for either fixed word
modulo thirty. The last small check excludes all those pairs. -/
@[expose] public section
namespace WordBases
namespace Window

def unit (m : ℕ) (a x y : V) : Bool :=
  (a.1*x.2.1*y.2.2+a.2.1*x.2.2*y.1+a.2.2*x.1*y.2.1)%m ==
  (1+a.1*x.2.2*y.2.1+a.2.1*x.1*y.2.2+a.2.2*x.2.1*y.1)%m
def fixed6 : List V := [(0,0,1),
    (0,0,5),
    (0,1,0),
    (0,1,5),
    (0,2,3),
    (0,2,5),
    (0,3,1),
    (0,3,2),
    (0,3,4),
    (0,3,5),
    (0,4,3),
    (0,5,0),
    (0,5,1),
    (1,1,2),
    (1,1,4),
    (1,4,2),
    (2,1,0),
    (2,1,1),
    (2,2,1),
    (2,2,5),
    (2,4,5),
    (2,5,0),
    (2,5,4),
    (3,3,2),
    (3,3,4),
    (4,1,0),
    (4,1,2),
    (4,1,5),
    (4,2,1),
    (4,4,1),
    (4,4,5),
    (4,5,0)]
def moving6 : List (V × V) := [((0,0,1),(3,3,2)),
    ((0,0,5),(3,3,4)),
    ((0,1,3),(1,4,2)),
    ((0,2,5),(3,3,4)),
    ((0,4,3),(3,3,4))]
def possible6 : List V := [(0,1,5),
    (0,5,1),
    (1,4,2)]
def short30 : List V := [(1,28,26),
    (12,1,17),
    (12,11,7),
    (18,19,23),
    (18,29,13)]
def moving30 : List (V × V) := [((0,1,21),(1,28,26)),
    ((0,2,11),(3,21,16)),
    ((0,4,21),(9,27,16)),
    ((0,8,11),(27,9,16)),
    ((0,12,7),(9,3,20)),
    ((0,12,7),(21,27,20)),
    ((0,12,17),(3,21,10)),
    ((0,12,17),(27,9,10)),
    ((0,16,21),(21,3,16)),
    ((0,18,13),(9,3,20)),
    ((0,18,13),(21,27,20)),
    ((0,18,23),(3,21,10)),
    ((0,18,23),(27,9,10))]
def project (v : V) : V := (v.1%6, v.2.1%6, v.2.2%6)
def summary (x : V) : Bool :=
  fixed6.contains (project x) && (!(possible6.contains (project x)) || short30.contains x)
def summary2 (p : V × V) : Bool :=
  moving6.contains (project p.1,project p.2) && moving30.contains p
def stage1 := moving6.all fun p => fixed6.all fun x => fixed6.all fun y =>
  !(unit 6 p.1 x y && unit 6 p.2 x y) || (possible6.contains x && possible6.contains y)
def stage2 := moving30.all fun p => short30.all fun x => short30.all fun y =>
  !(unit 30 p.1 x y && unit 30 p.2 x y)
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private theorem high_summary : (high 7).all summary = true := by decide +kernel
private theorem pair_summary : (pairs 6).all summary2 = true := by decide +kernel
private theorem first : stage1 = true := by decide +kernel
private theorem last : stage2 = true := by decide +kernel

theorem exclusion {u v x y : V} (huv : (u,v) ∈ pairs 6)
    (hx : x ∈ high 7) (hy : y ∈ high 7)
    (u6 : unit 6 (project u) (project x) (project y) = true)
    (v6 : unit 6 (project v) (project x) (project y) = true)
    (u30 : unit 30 u x y = true) (v30 : unit 30 v x y = true) : False := by
  have m := List.all_eq_true.mp pair_summary _ huv
  have a := List.all_eq_true.mp high_summary _ hx
  have b := List.all_eq_true.mp high_summary _ hy
  simp only [summary,summary2,Bool.and_eq_true,List.contains_iff_mem] at m a b
  have g := first
  simp only [stage1,List.all_eq_true] at g
  have h := g _ m.1 _ a.1 _ b.1
  simp only [u6,v6,Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have sx := a.2
  have sy := b.2
  simp only [h.1,Bool.not_true,Bool.false_or,List.contains_iff_mem] at sx
  simp only [h.2,Bool.not_true,Bool.false_or,List.contains_iff_mem] at sy
  have check := last
  simp only [stage2,List.all_eq_true] at check
  have bad := check _ m.2 _ sx _ sy
  simp [u30,v30] at bad

end Window
end WordBases
