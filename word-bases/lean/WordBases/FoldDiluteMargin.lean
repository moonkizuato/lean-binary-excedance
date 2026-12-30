module
public import WordBases.FoldDiluteFirst

/-! An explicit margin test for exact support counts. Past index four a single comparison controls the entire tail at scaled lengths up to seven. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem only_of_margin (h : Regime B n z) (hn : 2 ≤ n)
    (p : ∀ k : ℕ, 0 < k → k ≠ r →
      branch (scaled n z) k + cost B*z < branch (scaled n z) r) :
    Only n z r := by
  intro ls g e
  obtain ⟨k,hk,f,a⟩ := active h hn g e
  have w := (envelope_spec (scaled_nonneg (by omega : 1 ≤ n) z)).1 r
  have d := show k=r from Classical.byContradiction (fun bad => (p k hk bad).not_ge (w.trans a))
  exact f.trans (by rw [d])

theorem remote (hx : 0 < x) (u : x ≤ 7) (hk : 4 ≤ k) :
    branch x k ≤ branch x 4 := by
  rcases eq_or_lt_of_le hk with e|e
  · rw [e]
  have h : 7 < junction 4 := by norm_num [junction]
  exact (decline hx (by decide) (u.trans_lt h) e).le

def lowTest : ℝ := 27/4 - 1/10000
def highTest : ℝ := 27/4 + 1/10000

theorem low_margin (k : ℕ) (hk : 0 < k) (g : k ≠ 2) :
    branch lowTest k+1/10000 < branch lowTest 2 := by
  rcases lt_or_ge k 4 with a|a
  · have e : k=1 ∨ k=3 := by omega
    rcases e with rfl|rfl <;> norm_num [branch,term,lowTest]
  have t : branch lowTest 4+1/10000 < branch lowTest 2 := by norm_num [branch,term,lowTest]
  exact lt_of_le_of_lt (add_le_add_left (remote (by norm_num [lowTest]) (by norm_num [lowTest]) a) _) t

theorem high_margin (k : ℕ) (hk : 0 < k) (g : k ≠ 3) :
    branch highTest k+1/10000 < branch highTest 3 := by
  rcases lt_or_ge k 4 with a|a
  · have e : k=1 ∨ k=2 := by omega
    rcases e with rfl|rfl <;> norm_num [branch,term,highTest]
  have t : branch highTest 4+1/10000 < branch highTest 3 := by norm_num [branch,term,highTest]
  exact lt_of_le_of_lt
    (add_le_add_left (remote (by norm_num [highTest]) (by norm_num [highTest]) a) _) t

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
