module
public import WordBases.FoldOrbitInteger

/-! The early change occurs in disjoint integer intervals, on one residue class of lengths per interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def Block (d n : ℕ) : Prop :=
  n%3=d%3 ∧ 27*d^2+31 < 89*d+16*n ∧ 57*d+16*n ≤ 27*d^2+17

theorem block_iff (h : startN ≤ n) (d : ℕ) :
    Block d n ↔ n%3=d%3 ∧ nominalWidth n < d ∧ d ≤ actualWidth n := by
  have p := (nominal_spec h).1
  have q := (second h).2.1
  have a : 0 ≤ width n (nominal n) := by linarith only [width_large p]
  have b : 0 ≤ width n (threshold n 2) := by linarith only [width_large q]
  rw [Block,← not_le,← actual_test h,← nominal_test h,
    ← Nat.floor_lt a,← Nat.floor_lt b,(integer_widths h).1,(integer_widths h).2,not_lt]
  exact and_congr_right (fun _ => and_comm)

theorem actual_below (h : startN ≤ n) : actualWidth n < n := by
  have q := (second h).2.1
  have b : 0 ≤ width n (threshold n 2) := by linarith only [width_large q]
  rw [← (integer_widths h).2,Nat.floor_lt b,width]
  linarith only [cut_pos q]

theorem gap_difference_count (h : startN ≤ n) :
    nominalIndex n=actualIndex n+(early n).ncard := by
  rw [← (endpoint_indices h).1,← (endpoint_indices h).2,early_count h]

theorem block_rule (h : startN ≤ n) : (early n).ncard=1 ↔ ∃ d, Block d n := by
  have k := gap_difference_count h
  have r := actual_below h
  have s := at_most_one h
  unfold nominalIndex actualIndex at k
  constructor
  · intro g
    refine ⟨n-3*actualIndex n,(block_iff h _).mpr ?_⟩
    unfold actualIndex
    omega
  rintro ⟨d,t⟩
  obtain ⟨a,b,c⟩ := (block_iff h d).mp t
  omega

theorem block_large (h : startN ≤ n) (p : Block d n) : 20000 < d := by
  have u := width_large (nominal_spec h).1
  have v : width n (nominal n) < (d:ℝ) := (nominal_test h d).mpr p.2.2
  exact_mod_cast u.trans v

theorem block_order (p : Block i m) (q : Block j n) (a : 3 ≤ i) (t : i < j) : m < n := by
  have f : i+1 ≤ j := by omega
  have b : 27*(i+1+j) ≥ 89 := by omega
  have c := Nat.mul_le_mul_left (j-(i+1)) b
  have d : (i+1)+(j-(i+1))=j := by omega
  have u : 27*i^2+17+89*j < 27*j^2+31+57*i := by
    nlinarith only [a,f,Nat.mul_le_mul_right (i+1+j) f,c,
      congrArg (fun v : ℕ => v*(i+1+j)) d,d]
  have l := p.2.2
  have r := q.2.1
  omega

theorem block_unique (h : startN ≤ n) (p : Block i n) (q : Block j n) : i=j := by
  have a := block_large h p
  have b := block_large h q
  rcases lt_trichotomy i j with t|t|t
  · exact (lt_irrefl _ (block_order p q (by omega) t)).elim
  · exact t
  exact (lt_irrefl _ (block_order q p (by omega) t)).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
