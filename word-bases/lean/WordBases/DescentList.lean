module
public import WordBases.DescentGrid

/-! Only the exhaustiveness of the first ten modular tests is supplied
externally. The kernel checks the final test for every remaining triple. -/
@[expose] public section
namespace WordBases.Window.Descent
open SequenceProofs RisingRows

/-- Gap lists in Lean order (last gap first). Height seven comes
first, then the one mixed triple at height six. -/
def finals : List Entry :=
  [
    ([0,0,0,0,0,0],[0,1,0,0,0,2157,0],[2160,0,0,0,2,0,1081]),
    ([0,0,0,0,0,0],[0,1,0,0,0,2157,0],[2160,0,0,0,2162,0,1081]),
    ([0,0,0,0,0,0],[0,1,0,0,0,2157,0],[2160,0,0,0,2,0,2161]),
    ([0,0,0,0,0,0],[0,1,0,0,0,2157,0],[2160,0,0,0,2162,0,2161]),
    ([2160,0,0,0,0,0,3],[0,0,0,0,0,2160,1],[0,0,0,0,0,2159,0]),
    ([2160,0,0,0,2160,0,3],[0,0,0,0,0,2160,1],[0,0,0,0,0,2159,0]),
    ([2160,0,0,0,0,0,1080],[0,0,0,0,0,2161,0],[0,0,0,0,0,0,1081]),
    ([2160,0,0,0,0,0,1080],[0,0,0,0,0,2161,0],[0,0,0,0,0,0,2161]),
    ([2161,0,0,0,0,0,1080],[0,1,0,0,0,1,0],[0,0,0,0,0,0,1078]),
    ([2161,0,0,0,0,0,1080],[0,1,0,0,0,1,0],[0,0,0,0,0,0,2158]),
    ([2160,0,0,0,2160,0,1080],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1081]),
    ([2160,0,0,0,2160,0,1080],[0,0,0,0,0,1,0],[0,0,0,0,0,0,2161]),
    ([2160,0,0,0,0,0,2160],[0,0,0,0,0,2161,0],[0,0,0,0,0,0,1081]),
    ([2160,0,0,0,0,0,2160],[0,0,0,0,0,2161,0],[0,0,0,0,0,0,2161]),
    ([2161,0,0,0,0,0,2160],[0,1,0,0,0,1,0],[0,0,0,0,0,0,1078]),
    ([2161,0,0,0,0,0,2160],[0,1,0,0,0,1,0],[0,0,0,0,0,0,2158]),
    ([2160,0,0,0,2160,0,2160],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1081]),
    ([2160,0,0,0,2160,0,2160],[0,0,0,0,0,1,0],[0,0,0,0,0,0,2161]),
    ([0,0,0,0,0],[1,0,0,0,2157,0],[0,0,0,2,0,1])
  ]

def front (x : Gaps) : ℕ := x.headD 0

def target (x y z : Gaps) : Prop :=
  (y.length=6 ∨ y.length=7) ∧ z.length=y.length ∧
    ((x.length=y.length ∧ front x≠0) ∨
     (x.length+1=y.length ∧ (front x≠0 ∨ front y≠0 ∨ front z≠0)))

/-- Finite external premise. This asserts only coverage, so spurious
entries in the finite list would be harmless if they fail the last test. -/
def Cover : Prop :=
  ∀ x y z : Gaps, boxed x → boxed y → boxed z → target x y z →
    test screen x y z = true → (x,y,z) ∈ finals

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem final_check :
    finals.all (fun t => !(test 2592 t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

theorem front_reduce (x : Gaps) : front (reduce x)=0 ↔ front x=0 := by
  cases x with
  | nil => rfl
  | cons g _ => exact clip_zero g

theorem target_reduce {x y z : Gaps} (t : target x y z) :
    target (reduce x) (reduce y) (reduce z) := by
  simpa only [target,reduce_length,ne_eq,front_reduce] using t

theorem exclude (cover : Cover) {x y z : Gaps} (t : target x y z)
    (d : vol (headRow x y) (columns y) (columns z)=1) : False := by
  have facts := t
  unfold target at facts
  have a : x.length≤8 := by omega
  have b : y.length≤8 := by omega
  have c : z.length≤8 := by omega
  have hit := cover _ _ _ (reduce_boxed x) (reduce_boxed y) (reduce_boxed z)
    (target_reduce t) (signed_test periods_screen a b c d)
  have check := List.all_eq_true.mp final_check _ hit
  have good := signed_test periods_end a b c d
  change (!test 2592 (reduce x) (reduce y) (reduce z)) = true at check
  rw [good] at check
  contradiction

end WordBases.Window.Descent
