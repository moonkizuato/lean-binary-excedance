module
public import WordBases.FoldQuartetAdvance

/-! Two ways to read a single-row transition toward the middle of a four-site vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

structure Channel (i : ℕ) (E : State → State → Prop) [DecidableRel E]
    (P : State → Prop) [DecidablePred P] : Prop where
  src : ∀ p s, #{q ∈ antidiagonal s | E p q} ≤ 2
  dst : ∀ q a, #{p ∈ antidiagonal a | E p q} ≤ if P q then 2 else 1
  flip : ∀ {p q}, E p q → (ready i p ↔ ¬P q)
  side : ∀ {p q}, E p q → p.1 ≤ i ∨ p.2 ≤ i

theorem first_channel (i : ℕ) : Channel i (edge i) (past i) := by
  refine ⟨fun p s => (singles_out p i s).trans ?_,fun q a => singles_in q i a,
    fun e => toggle e,?_⟩
  · split <;> decide
  intro p q e
  unfold edge at e
  omega

abbrev rev (j m : ℕ) (r q : State) := SparseEnds.link j m q r

theorem link_degree (j m a : ℕ) (q : State) :
    #{r ∈ antidiagonal a | rev j m r q} ≤ if ready j q then 2 else 1 := by
  conv_rhs => rw [← card_range (if ready j q then 2 else 1)]
  refine card_le_card_of_injOn
    (fun r => if ready j q ∧ q.1+r.1=j+1+m then 1 else 0) ?_ ?_
  · intro r hr
    simp only [mem_coe,mem_range]
    split_ifs <;> omega
  intro r hr u hu eq
  simp only [mem_coe,mem_filter,mem_antidiagonal,rev,SparseEnds.link] at hr hu
  dsimp only [ready] at eq
  split_ifs at eq <;> exact Prod.ext (by omega) (by omega)

theorem last_channel (j m : ℕ) : Channel m (rev j m) (ready j) := by
  refine ⟨?_,fun q a => link_degree j m a q,fun e => link_toggle (link_flip e),?_⟩
  · intro p s
    refine le_trans (card_le_card ?_) ((link_degree m j s p).trans ?_)
    · intro q h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,link_flip (mem_filter.mp h).2⟩
    split <;> decide
  intro p q e
  unfold rev SparseEnds.link at e
  omega

def entry (z : ℝ) (l i a : ℕ) :=
  ∑ p ∈ antidiagonal a, if ready i p then SparseEnds.border z l p else 0

def single (z : ℝ) (l a : ℕ) (E : State → State → Prop) [DecidableRel E] (q : State) :=
  ∑ p ∈ antidiagonal a with E p q, SparseEnds.border z l p

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
