module
public import WordBases.GapDichotomy

/-! Heights below twenty-eight obey a finite closure test. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd

def traces : List (List ℕ) :=
  [[7],[7,7],[7,11],[7,23],[19],[19,19],[19,19,19],[19,19,23],[19,23],[19,23,23]]

def passes (l : List ℕ) : Bool :=
  let x := follow (0,1,1) l
  let w := follow (2,3,2) l
  let g := content (cross x w)
  let z := plus x w
  decide (g ∣ z.1 ∧ g ∣ z.2.1 ∧ g ∣ z.2.2)

def extendsOK (l : List ℕ) (k : ℕ) : Bool :=
  if (l≠[] ∨ k%12=7) ∧ k%3≠0 ∧ (l.all (fun i => decide (i≤k)))=true ∧
      passes (l++[k])=true then decide (l++[k] ∈ traces) else true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem closed : (([]::traces).all fun l =>
    (List.range 28).all fun k => extendsOK l k) = true := by
  decide +kernel

theorem passed {l : List ℕ} (p : Possible l) : passes l=true := by
  simp only [passes,decide_eq_true_eq]
  exact p.1.divides (content_divides _)

def starts (l : List ℕ) := ∀ k t, l=k::t → k%12=7

theorem all_traces (l : List ℕ) (s : starts l) (p : Possible l)
    (sorted : l.Pairwise (· ≤ ·)) (small : ∀ k ∈ l, k<28) : l ∈ []::traces := by
  induction l using List.reverseRecOn with
  | nil => exact List.mem_cons_self
  | append_singleton l k ih =>
    have z := List.pairwise_append.mp sorted
    have first : starts l := by
      rintro i t rfl
      exact s i (t++[k]) rfl
    have mem := ih first p.prefix z.1 (fun i e => small i (List.mem_append.mpr (.inl e)))
    have v : k ∈ l++[k] := by simp
    have a := List.all_eq_true.mp closed l mem
    have b := List.all_eq_true.mp a k (List.mem_range.mpr (small k v))
    have r : l≠[] ∨ k%12=7 := by
      by_cases e : l=[]
      · subst l; exact Or.inr (s k [] rfl)
      exact Or.inl e
    have u : k%3≠0 := fun e => p.avoid v (Nat.dvd_of_mod_eq_zero e)
    have q : (l.all fun i => decide (i≤k))=true :=
      List.all_eq_true.mpr fun i h => decide_eq_true (z.2.2 i h k (by simp))
    rw [extendsOK,ite_eq_left ⟨r,u,q,passed p⟩,decide_eq_true_eq] at b
    exact List.mem_cons_of_mem _ b

theorem ordered (d r : ℕ) : (heights d r).Pairwise (· ≤ ·) ∧
    ∀ k ∈ heights d r, k≤wt r+1 := by
  induction d generalizing r with
  | zero => simp [heights]
  | succ d ih =>
    obtain ⟨n,e⟩ : ∃ n, r=2*n ∨ r=2*n+1 := ⟨r/2,by omega⟩
    obtain ⟨a,b⟩ := ih n
    rcases e with rfl|rfl
    · rw [heights_even,wt_even,List.pairwise_append]
      refine ⟨⟨a,by simp,?_⟩,?_⟩
      · intro i e j y
        rw [List.mem_singleton.mp y]
        exact b i e
      intro i e
      rcases List.mem_append.mp e with t|t
      · exact b i t
      exact (List.mem_singleton.mp t).le
    rw [heights_odd,wt_odd]
    exact ⟨a,fun i e => by have := b i e; omega⟩

end FilterOdd

end WordBases.Window.Head
