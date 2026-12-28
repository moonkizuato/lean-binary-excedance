module
public import WordBases.GapLift

/-! A closed calculation. The executable reports the row counts at each
stage. No assertion about evaluation is added to the environment. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows

def table1 := advance 0 1 1 1 1 2 initial
def table2 := advance 1 1 1 2 0 6 table1
def table3 := advance 1 2 1 2 0 30 table2
def table4 := advance 1 4 4 1 1 48 table3
def table5 := advance 4 4 4 3 0 819 table4
def table6 := advance 4 12 4 3 0 18981 table5
def table7 := advance 4 36 5 2 1 2336 table6
def table8 := advance 5 72 6 2 1 1088 table7
def table9 := advance 6 144 6 3 0 3822957 table8
def table10 := advance 6 432 7 2 1 12416 table9
def table11 := advance 7 864 8 2 1 28508416 table10
def table12 := advance 8 1728 8 3 0 133209859689 table11

def cleared := table12.isEmpty

theorem no_bad {x y z : Gaps} (checked : cleared = true) (bad : violates x y z) : False := by
  have h0 := firstBox bad
  have h1 : containsTriple 1 1 table1 x y z :=
    preserve (H:=1) (k:=1) (e:=1) (q:=2) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 : containsTriple 1 2 table2 x y z :=
    preserve (H:=1) (k:=2) (e:=0) (q:=6) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 : containsTriple 1 4 table3 x y z :=
    preserve (H:=1) (k:=2) (e:=0) (q:=30) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 : containsTriple 4 4 table4 x y z :=
    preserve (H:=4) (k:=1) (e:=1) (q:=48) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 : containsTriple 4 12 table5 x y z :=
    preserve (H:=4) (k:=3) (e:=0) (q:=819) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 : containsTriple 4 36 table6 x y z :=
    preserve (H:=4) (k:=3) (e:=0) (q:=18981) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 : containsTriple 5 72 table7 x y z :=
    preserve (H:=5) (k:=2) (e:=1) (q:=2336) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 : containsTriple 6 144 table8 x y z :=
    preserve (H:=6) (k:=2) (e:=1) (q:=1088) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 : containsTriple 6 432 table9 x y z :=
    preserve (H:=6) (k:=3) (e:=0) (q:=3822957) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 : containsTriple 7 864 table10 x y z :=
    preserve (H:=7) (k:=2) (e:=1) (q:=12416) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 : containsTriple 8 1728 table11 x y z :=
    preserve (H:=8) (k:=2) (e:=1) (q:=28508416) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 : containsTriple 8 5184 table12 x y z :=
    preserve (H:=8) (k:=3) (e:=0) (q:=133209859689) bad
      (by decide) (by decide) (by decide) (by decide +kernel) h11
  obtain ⟨a,b,c,mem,_⟩ := h12
  have emp : table12 = [] := List.isEmpty_iff.mp checked
  rw [emp] at mem
  exact List.not_mem_nil mem

private theorem strip {a : Gaps} (ha : a.length = 5) (clean : ¬abnormal a) :
    ∃ x, wt x = 2 ∧ word a = 8*x+7 := by
  have e : a.take 3 = [0,0,0] := not_not.mp clean
  have shape := List.take_append_drop 3 a
  rw [e] at shape
  refine ⟨word (a.drop 3),?_,?_⟩
  · rw [word_wt,List.length_drop,ha]
  · conv => lhs; rw [← shape]
    simp only [List.cons_append,List.nil_append,word,pow_zero,one_mul]
    omega

private theorem reduce_first {r m n : ℕ} (checked : cleared = true)
    (wr : wt r = 5) (wm : wt m = 5) (wn : wt n = 5)
    (one : minor 5 r m n = 1) : ∃ x, wt x = 2 ∧ r = 8*x+7 := by
  obtain ⟨a,rfl⟩ := word_exists r
  obtain ⟨b,rfl⟩ := word_exists m
  obtain ⟨c,rfl⟩ := word_exists n
  rw [word_wt] at wr wm wn
  refine strip wr (fun bad => no_bad (x:=a) (y:=b) (z:=c) checked ⟨wr,wm,wn,bad,?_⟩)
  rw [columns_eq,columns_eq,columns_eq,wr,wm,wn]
  exact one

/-- Every row of a last-three-column unit with three weights five ends
in 111. The check also bounds the weight remaining before this suffix. -/
theorem strip_first {r m n : ℕ} (checked : cleared = true)
    (wr : wt r = 5) (wm : wt m = 5) (wn : wt n = 5)
    (unit : (minor 5 r m n)^2 = 1) : ∃ x, wt x = 2 ∧ r = 8*x+7 := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at unit
  rcases unit with ⟨e,_⟩|⟨e,_⟩
  · exact reduce_first checked wr wm wn e
  · have swap : minor 5 r n m = -minor 5 r m n := by
      unfold minor vol pos neg
      push_cast
      ring
    apply reduce_first checked wr wn wm
    rw [swap,e,neg_neg]

end Window
end WordBases
